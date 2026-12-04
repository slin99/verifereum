(* Main results: address-3 zero touches survive precompile OOG and frame
   reverts; positive transfers and ordinary-address controls do not. Cleanup
   is delayed until transaction/system finalization and rechecks emptiness. *)
Theory vfmRipemdTouch
Ancestors byte vfmSettlement vfmBlockDecode vfmRoot
Libs cv_transLib wordsLib

(* These signed cases are 11..15 of the production geth v1.17.10 fixture;
   1, 2 and 6 are the ordinary-address untouched/revert controls. *)
Definition ripemd_sender_def:
  ripemd_sender : address = 0x7e5f4552091a69125d5dfcb7b8c2659029395bdfw
End
val () = cv_auto_trans ripemd_sender_def;

Definition ripemd_call_def:
  ripemd_call (target:byte) (value:byte) =
    [0x5fw;0x5fw;0x5fw;0x5fw;0x60w;value;0x60w;target;
     0x62w;1w;0x86w;0xa0w;0xf1w;0x50w]
End
val () = cv_auto_trans ripemd_call_def;

Definition ripemd_target_def:
  ripemd_target (n:num) : address = if 11 ≤ n then 3w else 0xaaw
End
val () = cv_auto_trans ripemd_target_def;

Definition ripemd_accounts_def:
  ripemd_accounts (n:num) =
    update_account ripemd_sender
      (empty_account_state with balance := 1000000)
    (update_account (ripemd_target n)
      (empty_account_state with storage := update_storage 0w 7w empty_storage)
    (update_account 0xd0w
      (empty_account_state with <|nonce := 1; code := [0x60w;0xaaw;0xffw]|>)
    (update_account 0xc0w
      (empty_account_state with <|nonce := 1;
        balance := if n = 14 ∨ n = 15 then 1 else 0;
        code := if n = 2 ∨ n = 12 then ripemd_call 0xb0w 0w ++ [0w] else
                if n = 6 then ripemd_call 0xd0w 0w ++ [0x5fw;0x5fw;0xfdw] else
                if n = 11 then [0x5fw;0x5fw;0x5fw;0x5fw;0x5fw;
                  0x60w;3w;0x60w;1w;0xf1w;0x50w;0w] else
                if n = 13 then ripemd_call 3w 0w ++ [0x5fw;0x5fw;0xfdw] else
                if n = 14 then [0x5fw;0x5fw;0x61w;1w;0xe0w;0x5fw;
                  0x60w;1w;0x60w;3w;0x60w;1w;0xf1w;0x50w;0w] else
                if n = 15 then ripemd_call 3w 1w ++ [0x5fw;0x5fw;0xfdw]
                else [0w]|>)
    (if n = 2 ∨ n = 12 then update_account 0xb0w
      (empty_account_state with <|nonce := 1;
        code := ripemd_call (if n = 12 then 3w else 0xd0w) 0w ++
                [0x5fw;0x5fw;0xfdw]|>) empty_accounts
     else empty_accounts))))
End
val () = cv_auto_trans ripemd_accounts_def;

Definition ripemd_rlp_def:
  ripemd_rlp = RLPL (MAP rlp_number [0;2;200000] ++
    [RLPB (word_to_bytes (0xc0w:address) T); rlp_number 0; RLPB []] ++
    MAP rlp_number [2710;
      0x3132da476679984a3c3bb5b58d81b0308720d56af0156998aa9e80d219cfa61an;
      0x35488ecdde1549aa20143a13aee74329cef657e962e2d50056b9930555a66c6en])
End
val () = cv_auto_trans $ REWRITE_RULE [GSYM word_to_bytes_be_def] ripemd_rlp_def;

Definition ripemd_run_def:
  ripemd_run (n:num) =
    case transaction_from_rlp 1337 1 ripemd_rlp of NONE => NONE | SOME tx =>
    if tx.from <> ripemd_sender then NONE else
    run_transaction (Collect empty_domain) F 1337 []
      (settlement_block 0x300w) (ripemd_accounts n) tx
End
val () = cv_auto_trans ripemd_run_def;

Definition ripemd_observation_def:
  ripemd_observation (n:num) = OPTION_MAP (\(tr,accounts).
    (tr.result, tr.gasUsed,
     lookup_storage 0w (lookup_account (ripemd_target n) accounts).storage,
     (lookup_account (ripemd_target n) accounts).balance,
     word_of_bytes T (0w:bytes32) (state_root accounts))) (ripemd_run n)
End
val () = cv_auto_trans $
  REWRITE_RULE [GSYM word_of_bytes_be_def] ripemd_observation_def;

Theorem ripemd_oog_deletes_storage:
  ripemd_observation 11 = SOME (NONE,21119,0w,0,
    0x09dfecfdb64e96d2621d990a77c83d9dd6e3bf54ea47a483dd575b8870d6da56w)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_child_revert_deletes_storage:
  ripemd_observation 12 = SOME (NONE,24342,0w,0,
    0x2e144fcc1845fa11e91f4c665d2ddfe3a2d7015a9ecfcff4a5070a1ca63c3078w)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_top_revert_deletes_storage:
  ripemd_observation 13 = SOME (SOME Reverted,21723,0w,0,
    0x28f8aca4ab2fde11eee57284e05cd17e521fd7fa5bea291a9f4e2d106d9fcac8w)
Proof
  CONV_TAC cv_eval
QED

(* RIPEMD costs 2400 gas for 480 bytes: gas 1 plus the value stipend
   therefore really is insufficient, rather than a successful value call. *)
Theorem ripemd_positive_oog_preserves_storage:
  ripemd_observation 14 = SOME (NONE,55166,7w,0,
    0x57a1ce50f0ffef87ae578ceddde97333a40f89da8dca8ef4910ffe6c1e5cdaaew)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_positive_revert_preserves_storage:
  ripemd_observation 15 = SOME (SOME Reverted,53423,7w,0,
    0x8bdcdf657750d09b4ce9f8e7491e4686747b9dd4ade7e87bb809762a3397fd00w)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_ordinary_untouched_control:
  ripemd_observation 1 = SOME (NONE,21000,7w,0,
    0x5b7b0c52771e1cf76d80bcb8b78d02a08b6f7b263b1b112c48d3547e99c3ce8bw)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_ordinary_child_revert_control:
  ripemd_observation 2 = SOME (NONE,33845,7w,0,
    0x3d4c6c09488dd895cfb70431853b49f4e9ebf74cb9ff32daa21dfff17988d326w)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_ordinary_top_revert_control:
  ripemd_observation 6 = SOME (SOME Reverted,31226,7w,0,
    0x416735289b014a8396f4b56a35b4fea149a68b736723903dd8d07552756a1e71w)
Proof
  CONV_TAC cv_eval
QED

(* System-origin messages skip the outer transfer/touch. Internal calls still
   install the historical marker, and system finalization must honor it. *)
Definition ripemd_system_accounts_def:
  ripemd_system_accounts code balance =
    update_account 0xc0w
      (empty_account_state with <|nonce := 1; code := code; balance := balance|>)
    (update_account 3w
      (empty_account_state with storage := update_storage 0w 7w empty_storage)
    (update_account 0xaaw
      (empty_account_state with storage := update_storage 0w 9w empty_storage)
      empty_accounts))
End
val () = cv_auto_trans ripemd_system_accounts_def;

Definition ripemd_system_observation_def:
  ripemd_system_observation target code balance =
    OPTION_MAP (\(_,accounts,_).
      (lookup_storage 0w (lookup_account 3w accounts).storage,
       (lookup_account 3w accounts).balance,
       lookup_storage 0w (lookup_account 0xaaw accounts).storage))
      (run_system_transaction F (Collect empty_domain) 1337 []
        (settlement_block 0x300w) (ripemd_system_accounts code balance) target [])
End
val () = cv_auto_trans ripemd_system_observation_def;

Theorem ripemd_system_origin_does_not_touch:
  ripemd_system_observation 3w [0w] 0 = SOME (7w,0,9w)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_system_ordinary_untouched:
  ripemd_system_observation 0xc0w [0w] 0 = SOME (7w,0,9w)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_staticcall_revert:
  ripemd_system_observation 0xc0w
    [0x5fw;0x5fw;0x5fw;0x5fw;0x60w;3w;0x60w;1w;0xfaw;0x50w;
     0x5fw;0x5fw;0xfdw] 0 = SOME (0w,0,9w)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_selfdestruct_zero:
  ripemd_system_observation 0xc0w [0x60w;3w;0xffw] 0 = SOME (0w,0,9w)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_positive_then_zero_revert:
  ripemd_system_observation 0xc0w
    (ripemd_call 3w 1w ++ ripemd_call 3w 0w ++ [0x5fw;0x5fw;0xfdw]) 1 =
    SOME (7w,0,9w)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_zero_then_credit_preserves_storage:
  ripemd_system_observation 0xc0w
    (ripemd_call 3w 0w ++ ripemd_call 3w 1w ++ [0w]) 1 = SOME (7w,1,9w)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_callcode_does_not_touch:
  ripemd_system_observation 0xc0w
    [0x5fw;0x5fw;0x5fw;0x5fw;0x5fw;0x60w;3w;0x60w;1w;0xf2w;0x50w;0w] 0 =
    SOME (7w,0,9w)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_delegatecall_does_not_touch:
  ripemd_system_observation 0xc0w
    [0x5fw;0x5fw;0x5fw;0x5fw;0x60w;3w;0x60w;1w;0xf4w;0x50w;0w] 0 =
    SOME (7w,0,9w)
Proof
  CONV_TAC cv_eval
QED

Definition ripemd_top_message_observation_def:
  ripemd_top_message_observation value =
    OPTION_MAP (\(tr,accounts).
      (tr.result, tr.gasUsed,
       lookup_storage 0w (lookup_account 3w accounts).storage))
      (run_transaction (Collect empty_domain) F 1 []
        (settlement_block 0x300w)
        (update_account 3w
          (empty_account_state with storage := update_storage 0w 7w empty_storage)
          (settlement_accounts 1000000))
        (settlement_tx with <|to := SOME 3w; value := value; gasLimit := 21001|>))
End
val () = cv_auto_trans ripemd_top_message_observation_def;

Theorem ripemd_top_message_oog:
  ripemd_top_message_observation 0 = SOME (SOME OutOfGas,21001,0w)
Proof
  CONV_TAC cv_eval
QED

Theorem ripemd_top_message_positive_oog:
  ripemd_top_message_observation 1 = SOME (SOME OutOfGas,21001,7w)
Proof
  CONV_TAC cv_eval
QED

