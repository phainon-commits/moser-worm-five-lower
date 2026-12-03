import Cloud.Late.Archive113
import Cloud.LateTail.Partial10P0768Hole0066
namespace FifthStrict.CloudLateUnion.Small0768H0066
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def Remaining : Prop := CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0066.open0000 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0066.open0001 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0066.open0002 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0066.open0003 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0066.open0004 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0066.open0005 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0066.open0006 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0066.open0007 ∧ True
theorem reaches (h : Remaining) : CloudLate.Reaches CloudLate.Part0768.hole66 :=
  FifthStrict.CloudLate.LateTail.Partial10P0768Hole0066.reaches ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,True.intro⟩
end FifthStrict.CloudLateUnion.Small0768H0066
