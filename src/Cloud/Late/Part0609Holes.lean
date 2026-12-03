import Cloud.Late.Core
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0609
def hole1 : Box := [(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-5506724202611597),(-2719696793371279,0),(-2152720621883098,0)]
def Holes : Prop := Reaches hole1 ∧ True
end Part0609
end FifthStrict.CloudLate
