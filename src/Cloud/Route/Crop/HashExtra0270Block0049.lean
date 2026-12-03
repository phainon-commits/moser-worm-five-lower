import Cloud.Route.Crop.HashScope0270
import Cloud.Route.Crop.AppliedLinksPart0270Block0049
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0270Block0049
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxes : List Box := [P270L10155S1O0.box,P270L10353S1O0.box,P270L10353S3O0.box,P270L10353S4O0.box,P270L10353S5O0.box,P270L10353S7O0.box,P270L10353S13O0.box,P270L10355S1O0.box,P270L10356S8O0.box,P270L10359S7O0.box,P270L10386S1O0.box,P270L10685S12O0.box,P270L10685S13O0.box,P270L10685S14O0.box,P270L10687S5O0.box,P270L10687S6O0.box]
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  intro b mem p w inside
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases AppliedLinksPart0270Block0049.rowP270L10155S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10353S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10353S3O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10353S4O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10353S5O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10353S7O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10353S13O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10355S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10356S8O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10359S7O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10386S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10685S12O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10685S13O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10685S14O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10687S5O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
  · rcases AppliedLinksPart0270Block0049.rowP270L10687S6O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0270.toSnapshot p hit)
end FifthStrict.CloudRoute.Crop.HashExtra0270Block0049
