import Cloud.Route.Crop.HashScope0768
import Cloud.Route.Crop.AppliedLinksPart0768Block0261
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0768Block0261
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxes : List Box := [P768L34783S8O0.box,P768L34784S1O0.box,P768L34784S4O0.box,P768L34784S5O0.box,P768L34786S2O0.box,P768L34786S3O0.box,P768L34786S12O0.box,P768L34786S13O0.box,P768L34790S1O0.box,P768L34802S1O0.box,P768L34802S2O0.box,P768L34802S8O0.box,P768L34802S9O0.box,P768L34802S16O0.box,P768L34802S17O0.box,P768L34803S8O0.box]
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  intro b mem p w inside
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases AppliedLinksPart0768Block0261.rowP768L34783S8O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34784S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34784S4O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34784S5O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34786S2O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34786S3O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34786S12O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34786S13O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34790S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34802S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34802S2O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34802S8O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34802S9O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34802S16O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34802S17O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0261.rowP768L34803S8O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
end FifthStrict.CloudRoute.Crop.HashExtra0768Block0261
