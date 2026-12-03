import Cloud.Late.Archive113
import Cloud.LateTail.Partial10P0768Hole0069
namespace FifthStrict.CloudLateUnion.Small0768H0069
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def Remaining : Prop := CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0069.open0000 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0069.open0001 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0069.open0002 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0069.open0003 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0069.open0004 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0069.open0005 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0069.open0006 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0069.open0007 ∧ True
theorem reaches (h : Remaining) : CloudLate.Reaches CloudLate.Part0768.hole69 :=
  FifthStrict.CloudLate.LateTail.Partial10P0768Hole0069.reaches ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,True.intro⟩
end FifthStrict.CloudLateUnion.Small0768H0069
