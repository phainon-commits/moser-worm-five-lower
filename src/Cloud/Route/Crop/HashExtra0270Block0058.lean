import Cloud.Route.Crop.HashScope0270
import Cloud.Route.Crop.AppliedLinksPart0270Block0058
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0270Block0058
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxes : List Box := [P270L17854S8O0.box,P270L17854S9O0.box,P270L17854S10O0.box,P270L17854S11O0.box,P270L17854S12O0.box,P270L17854S13O0.box,P270L17854S14O0.box,P270L17854S15O0.box,P270L17854S16O0.box,P270L17854S17O0.box,P270L17854S18O0.box,P270L17854S19O0.box,P270L17854S20O0.box,P270L17854S21O0.box,P270L17854S22O0.box,P270L17854S23O0.box]
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  intro b mem p w inside
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S8O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S9O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S10O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S11O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S12O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S13O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S14O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S15O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S16O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S17O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S18O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S19O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S20O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S21O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S22O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0058.rowP270L17854S23O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
end FifthStrict.CloudRoute.Crop.HashExtra0270Block0058
