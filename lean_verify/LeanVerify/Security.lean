import LeanVerify.Invariants
namespace LeanVerify
theorem farad_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : faradMint st amt val = none := by
  simp [faradMint, hLock]

theorem farad_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * faradUnitCostWei) : faradMint st amt val = none := by
  unfold faradMint
  simp [Nat.not_le_of_lt hUnder]

theorem farad_zero_owner_rejected (st : ContractState) :
    faradAcceptOwner st 0 = none := by
  simp [faradAcceptOwner]
end LeanVerify
