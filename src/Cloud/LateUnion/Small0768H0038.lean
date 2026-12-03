import Cloud.Late.Archive113
import Cloud.LateCap.B207d5c28c8b95fc689
import Cloud.LateCap.B5dceeadf9c1c897fbd
import Cloud.LateCap.B5fc6fae25b5f9548ee
import Cloud.LateCap.B6825f75e6af100948c
import Cloud.LateCap.Bbcbff2835c286954b4
import Cloud.LateCap.Bc82d7771a1929d6c0e
import Cloud.LateCap.Bdbf8e79ab735c9bb83
import Cloud.LateTail.Partial10P0768Hole0038
namespace FifthStrict.CloudLateUnion.Small0768H0038
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def Remaining : Prop := CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0003 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0007 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0008 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0009 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0010 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0011 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0012 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0014 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0015 ∧ True
theorem reaches (h : Remaining) : CloudLate.Reaches CloudLate.Part0768.hole38 :=
  FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.reaches ⟨(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0000 FifthStrict.CloudLateCap.B207d5c28c8b95fc689.b (by decide +kernel) FifthStrict.CloudLateCap.B207d5c28c8b95fc689.reaches),(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0001 FifthStrict.CloudLateCap.B5fc6fae25b5f9548ee.b (by decide +kernel) FifthStrict.CloudLateCap.B5fc6fae25b5f9548ee.reaches),(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0002 FifthStrict.CloudLateCap.B5dceeadf9c1c897fbd.b (by decide +kernel) FifthStrict.CloudLateCap.B5dceeadf9c1c897fbd.reaches),h.1,(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0004 FifthStrict.CloudLateCap.B6825f75e6af100948c.b (by decide +kernel) FifthStrict.CloudLateCap.B6825f75e6af100948c.reaches),(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0005 FifthStrict.CloudLateCap.Bdbf8e79ab735c9bb83.b (by decide +kernel) FifthStrict.CloudLateCap.Bdbf8e79ab735c9bb83.reaches),(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0006 FifthStrict.CloudLateCap.Bbcbff2835c286954b4.b (by decide +kernel) FifthStrict.CloudLateCap.Bbcbff2835c286954b4.reaches),h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0038.open0013 FifthStrict.CloudLateCap.Bc82d7771a1929d6c0e.b (by decide +kernel) FifthStrict.CloudLateCap.Bc82d7771a1929d6c0e.reaches),h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,True.intro⟩
end FifthStrict.CloudLateUnion.Small0768H0038
