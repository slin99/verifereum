Theory vfmAuthorizationExistence
Ancestors byte vfmAuthorizationTransaction vfmRoot
Libs cv_transLib wordsLib

(* Main results: one signed transaction distinguishes absent authorities from
   funded, storage-only, and explicitly present all-default authorities. Check
   the actual authRefund, receipt gas, settled state, and complete state roots.
   Expected values agree with geth v1.15.11 and EELS Osaka commit
   97166d93ff7d0250e1528cf42bebb9814f131476.
   Sender key 1, authority key 2; chain 1, nonce 0, priority/max fees 1/3,
   gas 50000, no value/calldata. *)
Definition existence_signed_rlp_def:
  existence_signed_rlp =
    RLPL (MAP rlp_number [1; 0; 1; 3; 50000] ++
      [RLPB (word_to_bytes (0x200w:address) T); rlp_number 0;
       RLPB []; RLPL []; RLPL [auth_tx_valid_authorization]] ++
      MAP rlp_number [0;
        0x996fffe2d9e7b2f4dc7c88ffbfdac2b4b1a26314f7d35b97fca0c07d4985d034n;
        0x5c2a41740de106c443ae834c0958ae01bdb6c8d78ec6d12734bb1ddf6fec7a7cn])
End
val () = cv_auto_trans $ REWRITE_RULE [GSYM word_to_bytes_be_def]
  existence_signed_rlp_def;

Definition existence_accounts_def:
  existence_accounts (kind:num) =
    if kind = 0 then auth_tx_accounts else
    update_account auth_tx_authority
      (empty_account_state with <|
        present := (kind = 3);
        balance := if kind = 2 then 17 else 0;
        storage := if kind = 1 then update_storage 0w 1w empty_storage
                   else empty_storage |>) auth_tx_accounts
End
val () = cv_auto_trans existence_accounts_def;

Definition existence_observation_def:
  existence_observation (kind:num) =
    case transaction_from_rlp 1 1
      (RLPB (4w :: rlp_encode existence_signed_rlp)) of NONE => NONE | SOME tx =>
    let accounts = existence_accounts kind in
    case initial_state (Collect empty_domain) F 1 []
      (settlement_block 0x300w) accounts tx of NONE => NONE | SOME initial =>
    OPTION_MAP (λ(tr, final).
      (tx.from, initial.txParams.authRefund, tr.result, tr.gasUsed,
       (lookup_account auth_tx_sender final).balance,
       (lookup_account auth_tx_sender final).nonce,
       (lookup_account auth_tx_authority final).balance,
       (lookup_account auth_tx_authority final).nonce,
       (lookup_account auth_tx_authority final).code,
       lookup_storage 0w (lookup_account auth_tx_authority final).storage,
       (lookup_account 0x300w final).balance))
      (run_transaction (Collect empty_domain) F 1 []
        (settlement_block 0x300w) accounts tx)
End
val () = cv_auto_trans existence_observation_def;

Theorem authorization_existence_absent_control:
  existence_observation 0 =
    SOME (auth_tx_sender, 0, NONE, 46000, 908000, 1, 0, 1,
          make_delegation 0x200w, 0w, 46000)
Proof
  CONV_TAC cv_eval
QED

Theorem authorization_existence_ordinary_control:
  existence_observation 2 =
    SOME (auth_tx_sender, 12500, NONE, 36800, 926400, 1, 17, 1,
          make_delegation 0x200w, 0w, 36800)
Proof
  CONV_TAC cv_eval
QED

Theorem authorization_existence_storage_only:
  existence_observation 1 =
    SOME (auth_tx_sender, 12500, NONE, 36800, 926400, 1, 0, 1,
          make_delegation 0x200w, 1w, 36800)
Proof
  CONV_TAC cv_eval
QED

Theorem authorization_existence_explicit_empty:
  existence_observation 3 =
    SOME (auth_tx_sender, 12500, NONE, 36800, 926400, 1, 0, 1,
          make_delegation 0x200w, 0w, 36800)
Proof
  CONV_TAC cv_eval
QED

Theorem authorization_existence_presence_distinguishes_empty:
  ¬account_exists empty_account_state ∧
  account_exists (empty_account_state with present := T) ∧
  account_empty (empty_account_state with present := T)
Proof
  CONV_TAC cv_eval
QED

Definition existence_roots_def:
  existence_roots (kind:num) =
    case transaction_from_rlp 1 1
      (RLPB (4w :: rlp_encode existence_signed_rlp)) of NONE => NONE | SOME tx =>
    let accounts = existence_accounts kind in
    OPTION_MAP (λ(tr, final).
      (word_of_bytes T (0w:bytes32) (state_root accounts),
       word_of_bytes T (0w:bytes32) (state_root final)))
      (run_transaction (Collect empty_domain) F 1 []
        (settlement_block 0x300w) accounts tx)
End
val () = cv_auto_trans $ REWRITE_RULE [GSYM word_of_bytes_be_def]
  existence_roots_def;

(* Explicit-default presence has a different pre-root from absence; the
   presence marker itself is not part of the account RLP encoding. *)
Theorem authorization_existence_absent_roots:
  existence_roots 0 = SOME
    (0xcfab777f534b3fcce74bba212295ee5fac166ca1a772dfcb6256c809e42940efw,
     0xc63255f004cd1cd13e6e3756afffd2a9dc691d250d120e1e4e670a2cba04dd6aw)
Proof
  CONV_TAC cv_eval
QED

Theorem authorization_existence_storage_only_roots:
  existence_roots 1 = SOME
    (0x1ce7fedc5de2e9884f154b8cace4b1ecd4604e04c6a345ae9a18c76611a03407w,
     0x2cb1e6802a1f8d68d3ef78c4693b406fac3ebda92898854bbf23b366c50b73f2w)
Proof
  CONV_TAC cv_eval
QED

Theorem authorization_existence_ordinary_roots:
  existence_roots 2 = SOME
    (0x755f84a53937acf219f30e78d81ad2fe98f3825422b9b6efc85db91fd7c430cdw,
     0x58e1d5849891a9c446b2314216f5d7f61fd3caf017869258cac7e80f05d19583w)
Proof
  CONV_TAC cv_eval
QED

Theorem authorization_existence_explicit_empty_roots:
  existence_roots 3 = SOME
    (0xeddce97e02b6ee3a9532310a594d45cca66a63beb70bd8fb3a04d45c793e7286w,
     0x89a80d901f27040beb522eeee29706ee44b40659ff23aa8415fe28fbc7011914w)
Proof
  CONV_TAC cv_eval
QED
