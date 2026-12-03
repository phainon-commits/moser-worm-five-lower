import Cloud.Route.Crop.HashScope0270
import Cloud.Route.Crop.AppliedLinksPart0270Block0029
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0270Block0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxes : List Box := [P270L8476S3O0.box,P270L8476S6O0.box,P270L8476S7O0.box,P270L8476S13O0.box,P270L8477S11O0.box,P270L8477S12O0.box,P270L8483S0O0.box,P270L8483S2O0.box,P270L8483S5O0.box,P270L8483S10O0.box,P270L8483S11O0.box,P270L8483S18O0.box,P270L8486S0O0.box,P270L8486S1O0.box,P270L8486S3O0.box,P270L8486S4O0.box]
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  intro b mem p w inside
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases AppliedLinksPart0270Block0029.rowP270L8476S3O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8476S6O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8476S7O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8476S13O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8477S11O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8477S12O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8483S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8483S2O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8483S5O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8483S10O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8483S11O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8483S18O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8486S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8486S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8486S3O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0029.rowP270L8486S4O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
end FifthStrict.CloudRoute.Crop.HashExtra0270Block0029
