Theory vfmTouchedAccounts
Ancestors byte vfmSettlement vfmBlockDecode vfmRoot
Libs cv_transLib wordsLib

(* Main results: successful ordinary touches delete storage-only empty accounts
   at finalization, but reverted touches, untouched accounts, and accounts
   credited after touching retain storage. CALLCODE/DELEGATECALL are controls.
   Signed fixtures and exact roots/gas were observed with geth v1.17.10,
   tag 1df30b18d9ed35ee9d28ffd4648442c2204554ad, chain ID 1337, Osaka.
   Prestates were committed without empty deletion and reopened before running. *)
Definition touched_sender_def:
  touched_sender : address = 0x7e5f4552091a69125d5dfcb7b8c2659029395bdfw
End
val () = cv_auto_trans touched_sender_def;

Definition touched_call_def:
  touched_call (target:byte) (value:byte) =
    [0x5fw; 0x5fw; 0x5fw; 0x5fw; 0x60w; value; 0x60w; target;
     0x62w; 1w; 0x86w; 0xa0w; 0xf1w; 0x50w]
End
val () = cv_auto_trans touched_call_def;

Definition touched_accounts_def:
  touched_accounts (n:num) =
    update_account touched_sender
      (empty_account_state with balance := 1000000)
    (update_account 0xaaw
      (empty_account_state with storage := update_storage 0w 7w empty_storage)
    (update_account 0xd0w
      (empty_account_state with <| nonce := 1; code := [0x60w; 0xaaw; 0xffw] |>)
    (update_account 0xc0w
      (empty_account_state with <| nonce := 1;
        balance := if n = 3 then 1 else 0;
        code := if n = 2 then touched_call 0xb0w 0w ++ [0w] else
                if n = 3 then touched_call 0xd0w 0w ++ touched_call 0xaaw 1w ++ [0w] else
                if n = 4 then touched_call 0xaaw 0w ++ [0w] else
                if n = 6 then touched_call 0xd0w 0w ++ [0x5fw; 0x5fw; 0xfdw] else
                if n = 7 then [0x5fw;0x5fw;0x5fw;0x5fw;0x60w;0xaaw;0x62w;1w;0x86w;0xa0w;0xfaw;0x50w;0w] else
                if n = 8 then [0x5fw;0x5fw;0x5fw;0x5fw;0x5fw;0x60w;0xaaw;0x62w;1w;0x86w;0xa0w;0xf2w;0x50w;0w] else
                if n = 9 then [0x5fw;0x5fw;0x5fw;0x5fw;0x60w;0xaaw;0x62w;1w;0x86w;0xa0w;0xf4w;0x50w;0w] else
                if n = 10 then [0x5fw;0x5fw;0xfdw] else [0w] |>)
    (if n = 2 then update_account 0xb0w
      (empty_account_state with <| nonce := 1;
        code := touched_call 0xd0w 0w ++ [0x5fw; 0x5fw; 0xfdw] |>) empty_accounts
     else empty_accounts))))
End
val () = cv_auto_trans touched_accounts_def;

(* Legacy transactions signed by private key 1, recovered by the real decoder. *)
Definition touched_rlp_def:
  touched_rlp (n:num) =
    RLPL (MAP rlp_number [0; if n = 5 ∨ n = 10 then 1 else 2; 200000] ++
      [RLPB (word_to_bytes (if n = 0 then 0xd0w else 0xc0w:address) T);
       rlp_number 0; RLPB []] ++
      MAP rlp_number (if n = 0 then [2710;
        0xeda19ce176676cb61f0d292671c61825ae182c8a6a38fc99219675a70fc40b4dn;
        0x3e5f2b964db3eec4e29111c482eab9a59e70b3681c7a72fb88c7ef21f5e8fe95n]
      else if n = 5 ∨ n = 10 then [2710;
        0xc249f31b5cf76bd6796187e97455634a081e42006aa7fbdbc3f7e79e7ffb557an;
        0x6c0d8eb815838baa6eb4e5ecdba28f2c73ce699976f0ba1fa6106ef59ef8bb73n]
      else [2710;
        0x3132da476679984a3c3bb5b58d81b0308720d56af0156998aa9e80d219cfa61an;
        0x35488ecdde1549aa20143a13aee74329cef657e962e2d50056b9930555a66c6en]))
End
val () = cv_auto_trans $ REWRITE_RULE [GSYM word_to_bytes_be_def] touched_rlp_def;

Definition touched_run_def:
  touched_run (n:num) =
    case transaction_from_rlp 1337 1 (touched_rlp n) of NONE => NONE | SOME tx =>
    if tx.from <> touched_sender then NONE else
    run_transaction (Collect empty_domain) F 1337 []
      (settlement_block (if n = 5 ∨ n = 10 then 0xaaw else 0x300w))
      (touched_accounts n) tx
End
val () = cv_auto_trans touched_run_def;

Definition touched_observation_def:
  touched_observation (n:num) = OPTION_MAP (λ(tr,accounts).
    (tr.result, tr.gasUsed,
     lookup_account 0xaaw accounts ≠ empty_account_state,
     lookup_storage 0w (lookup_account 0xaaw accounts).storage,
     (lookup_account 0xaaw accounts).balance,
     word_of_bytes T (0w:bytes32) (state_root accounts))) (touched_run n)
End
val () = cv_auto_trans $ REWRITE_RULE [GSYM word_of_bytes_be_def] touched_observation_def;

Theorem touched_untouched_control:
  touched_observation 1 = SOME (NONE, 21000, T, 7w, 0,
    0x5b7b0c52771e1cf76d80bcb8b78d02a08b6f7b263b1b112c48d3547e99c3ce8bw)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_selfdestruct_deletes_storage:
  touched_observation 0 = SOME (NONE, 28603, F, 0w, 0,
    0xa2b5f946b4a2682f6cbee767171bd47af34a5c710352eda5f13619c2667c5595w)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_reverted_child_preserves_storage:
  touched_observation 2 = SOME (NONE, 33845, T, 7w, 0,
    0x3d4c6c09488dd895cfb70431853b49f4e9ebf74cb9ff32daa21dfff17988d326w)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_credit_preserves_storage:
  touched_observation 3 = SOME (NONE, 63041, T, 7w, 1,
    0xf81bdc5b21c21aa2772c436cba3550c18b2a4246429c9876b177013340abcdf7w)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_zero_call_deletes_storage:
  touched_observation 4 = SOME (NONE, 23619, F, 0w, 0,
    0x9fc538cf9dfa08e73cebf33c7a7a2701916632599cbb4d6e7bd6b65a7bcca8e8w)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_zero_fee_deletes_storage:
  touched_observation 5 = SOME (NONE, 21000, F, 0w, 0,
    0x474c8f9ed05a6292d230a1b15af20e4cba7408e8b5bb6d6c6934e45af4805298w)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_top_revert_preserves_storage:
  touched_observation 6 = SOME (SOME Reverted, 31226, T, 7w, 0,
    0x416735289b014a8396f4b56a35b4fea149a68b736723903dd8d07552756a1e71w)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_static_call_deletes_storage:
  touched_observation 7 = SOME (NONE, 23616, F, 0w, 0,
    0xd62864b50301335d8affac0324474335a95aa587fc1817331736f6de7d431a48w)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_callcode_preserves_storage:
  touched_observation 8 = SOME (NONE, 23618, T, 7w, 0,
    0xe4feea2c2a679407a50eb7c13c84533c55c300bef61a10da9f6ccf7ac9dbdf9ew)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_delegatecall_preserves_storage:
  touched_observation 9 = SOME (NONE, 23616, T, 7w, 0,
    0x73916d40bc6d00ddae9f9d35b1a637d1bddd49ac228f18e1797e18db27241f91w)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_zero_fee_after_revert_deletes_storage:
  touched_observation 10 = SOME (SOME Reverted, 21004, F, 0w, 0,
    0xef3ae859a20f478a17e5585c2ec9f881272ce728429aa281b450c635f1c359ccw)
Proof
  CONV_TAC cv_eval
QED

Definition touched_prestate_roots_def:
  touched_prestate_roots = MAP (λn.
    word_of_bytes T (0w:bytes32) (state_root (touched_accounts n)))
    [0;1;2;3;4;5;6;7;8;9;10]
End
val () = cv_auto_trans $ REWRITE_RULE [GSYM word_of_bytes_be_def] touched_prestate_roots_def;

Theorem touched_prestate_roots_match_reference:
  touched_prestate_roots =
   [0x7657b3b46f24aaf888c591721dd5b117b2c06849523601c8af6cc06783e56c88w;
    0x7657b3b46f24aaf888c591721dd5b117b2c06849523601c8af6cc06783e56c88w;
    0x5ce0ee95f29dc163b551832ca1c5fde49d337570a11d129037c1fccb87a524a6w;
    0xc45d79acc06daadf455ae409eb52d25d18577bc7862f3f3c15495442b5b6b65fw;
    0xe6d4423126f0ea3e245217596712c528a3c4641f75258a299b91fb1c7d2daa31w;
    0x7657b3b46f24aaf888c591721dd5b117b2c06849523601c8af6cc06783e56c88w;
    0x5cc59a5cc52e076b70563f5c9995971fd69bbb42b22dfb2cd77b7b60f2b6e27cw;
    0xf6dbd882f066f68c2d50820c37e10b6358cc8fabc0f9859094fcf2e01d118da0w;
    0x30c5dd1b28dabc9a8b26ab22ee7b3021ff6b030e1f7edcc5a38449a3127b9f92w;
    0x545b63141641a91d962fad643e39b07279ab52f0de4a0064dc537ce38c8ca1b6w;
    0x19201c079b51a54b453cb035cf802eaca786c31f7c606d07658999f1c0ae8f22w]
Proof
  CONV_TAC cv_eval
QED

(* The outer system call has no balance transfer and does not touch its target. *)
Definition touched_system_observation_def:
  touched_system_observation = OPTION_MAP (λ(output,accounts,dom).
    (output, lookup_account 0xaaw accounts ≠ empty_account_state,
     lookup_storage 0w (lookup_account 0xaaw accounts).storage,
     word_of_bytes T (0w:bytes32) (state_root accounts)))
    (run_system_transaction F (Collect empty_domain) 1337 []
      (settlement_block 0x300w) (touched_accounts 1) 0xaaw [])
End
val () = cv_auto_trans $ REWRITE_RULE [GSYM word_of_bytes_be_def] touched_system_observation_def;

Theorem touched_system_origin_preserves_storage_only_target:
  touched_system_observation = SOME ([], T, 7w,
    0x7657b3b46f24aaf888c591721dd5b117b2c06849523601c8af6cc06783e56c88w)
Proof
  CONV_TAC cv_eval
QED

Definition touched_system_internal_def:
  touched_system_internal (n:num) = OPTION_MAP (λ(output,accounts,dom).
    (output, lookup_account 0xaaw accounts ≠ empty_account_state,
     lookup_storage 0w (lookup_account 0xaaw accounts).storage,
     (lookup_account 0xaaw accounts).balance))
    (run_system_transaction F (Collect empty_domain) 1337 []
      (settlement_block 0x300w) (touched_accounts n) 0xc0w [])
End
val () = cv_auto_trans touched_system_internal_def;

Theorem touched_system_internal_call_deletes_storage:
  touched_system_internal 4 = SOME ([], F, 0w, 0)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_system_reverted_child_preserves_storage:
  touched_system_internal 2 = SOME ([], T, 7w, 0)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_system_top_revert_preserves_storage:
  touched_system_internal 6 = SOME ([], T, 7w, 0)
Proof
  CONV_TAC cv_eval
QED

Theorem touched_system_credit_preserves_storage:
  touched_system_internal 3 = SOME ([], T, 7w, 1)
Proof
  CONV_TAC cv_eval
QED

(* A top-level ordinary message touches its storage-only recipient, unlike
   the outer system message. The normal sender's incremented nonce survives
   even when settlement consumes its entire balance. *)
Definition touched_top_message_def:
  touched_top_message = OPTION_MAP (λ(tr,accounts).
    (tr.result, tr.gasUsed,
     lookup_account 0xaaw accounts ≠ empty_account_state,
     lookup_storage 0w (lookup_account 0xaaw accounts).storage,
     (lookup_account 0x100w accounts).balance,
     (lookup_account 0x100w accounts).nonce))
    (run_transaction (Collect empty_domain) F 1 []
      (settlement_block 0x300w)
      (update_account 0xaaw
        (empty_account_state with storage := update_storage 0w 7w empty_storage)
        (settlement_accounts 42000))
      (settlement_tx with to := SOME 0xaaw))
End
val () = cv_auto_trans touched_top_message_def;

Theorem touched_top_message_deletes_storage_preserves_sender:
  touched_top_message = SOME (NONE, 21000, F, 0w, 0, 1)
Proof
  CONV_TAC cv_eval
QED
