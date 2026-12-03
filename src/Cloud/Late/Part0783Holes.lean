import Cloud.Late.Core
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0783
def hole1 : Box := [(9432317002704587,10611356628042660),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(11886700336138004,13524609260440812),(-12238635570170754,-10878787173485114),(15069044353181679,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,4843621399236968)]
def Holes : Prop := Reaches hole1 ∧ True
end Part0783
end FifthStrict.CloudLate
