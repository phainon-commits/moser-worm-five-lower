import Cloud.Route.Crop.HashScope0768
import Cloud.Route.Crop.AppliedLinksPart0768Block0227
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashExtra0768Block0227
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxes : List Box := [P768L30393S9O0.box,P768L30393S10O0.box,P768L30393S11O0.box,P768L30393S26O0.box,P768L30393S36O0.box,P768L30393S39O0.box,P768L30393S40O0.box,P768L30394S1O0.box,P768L30397S0O0.box,P768L30397S8O0.box,P768L30397S11O0.box,P768L30397S12O0.box,P768L30397S25O0.box,P768L30407S0O0.box,P768L30407S1O0.box,P768L30407S3O0.box]
theorem sound : CloudAdaptive.Sound stationaryView boxes := by
  intro b mem p w inside
  simp only [boxes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases AppliedLinksPart0768Block0227.rowP768L30393S9O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30393S10O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30393S11O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30393S26O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30393S36O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30393S39O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30393S40O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30394S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30397S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30397S8O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30397S11O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30397S12O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30397S25O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30407S0O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30407S1O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
  · rcases AppliedLinksPart0768Block0227.rowP768L30407S3O0 p w inside with high | hit
    · exact .inl high
    · exact .inr (HashScope0768.toSnapshot p hit)
end FifthStrict.CloudRoute.Crop.HashExtra0768Block0227
