import LeanVerify.Transitions
namespace LeanVerify
def faradSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= faradMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
