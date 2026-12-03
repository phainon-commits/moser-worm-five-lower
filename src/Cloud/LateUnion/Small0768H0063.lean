import Cloud.Late.Archive113
import Cloud.LateTail.Partial10P0768Hole0063
namespace FifthStrict.CloudLateUnion.Small0768H0063
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def Remaining : Prop := CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0063.open0000 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0063.open0001 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0063.open0002 ∧ True
theorem reaches (h : Remaining) : CloudLate.Reaches CloudLate.Part0768.hole63 :=
  FifthStrict.CloudLate.LateTail.Partial10P0768Hole0063.reaches ⟨h.1,h.2.1,h.2.2.1,True.intro⟩
end FifthStrict.CloudLateUnion.Small0768H0063
