import Cloud.Route.Crop.HashScope0270
import Cloud.Route.Crop.AppliedLinksPart0270Block0054
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0270Block0054
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxes : List Box := [P270L15650S3O0.box,P270L15650S5O0.box,P270L15807S0O0.box,P270L15807S1O0.box,P270L15846S1O0.box,P270L15888S0O0.box,P270L15888S9O0.box,P270L15888S10O0.box,P270L15888S11O0.box,P270L15888S12O0.box,P270L15888S13O0.box,P270L15888S14O0.box,P270L15888S19O0.box,P270L15888S20O0.box,P270L15888S26O0.box,P270L15888S27O0.box]
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  intro b mem p w inside
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases AppliedLinksPart0270Block0054.rowP270L15650S3O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15650S5O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15807S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15807S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15846S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15888S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15888S9O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15888S10O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15888S11O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15888S12O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15888S13O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15888S14O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15888S19O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15888S20O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15888S26O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0054.rowP270L15888S27O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
end FifthStrict.CloudRoute.Crop.HashExtra0270Block0054
