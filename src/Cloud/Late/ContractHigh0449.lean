import Cloud.Late.ContractCore
import Cloud.Late.Part0449Holes
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.CloudLate
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def contractP0449H3Tight : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(212227132560853208,219301370312881648),(8159090380113834,10878787173485113),(-6568548335107874,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6381482497529770),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]
theorem contractP0449H3Geometry : Reaches contractP0449H3Tight :=
  geometry (.corner [⟨⟨72057594037927936,[11,2,1,4,10]⟩,.terminal⟩] .done) contractP0449H3Tight (by decide +kernel)
theorem contractP0449H3 (moves : Preserves Part0449.hole3 contractP0449H3Tight) : Reaches Part0449.hole3 :=
  underContraction moves contractP0449H3Geometry
def contractP0449H5Tight : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-5951095458708154,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
theorem contractP0449H5Geometry : Reaches contractP0449H5Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,2,8,12,1,5,6,10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (2,0) .done .done))))) .done)) contractP0449H5Tight (by decide +kernel)
theorem contractP0449H5 (moves : Preserves Part0449.hole5 contractP0449H5Tight) : Reaches Part0449.hole5 :=
  underContraction moves contractP0449H5Geometry
def contractP0449H6Tight : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-5287924921195131,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4468983879770615),(-2719696793371279,0),(-2152720621883098,0)]
theorem contractP0449H6Geometry : Reaches contractP0449H6Tight :=
  geometry (.corner [⟨⟨10447459417164544,[0,7,8,1,5,6]⟩,.terminal⟩,⟨⟨43117420280397056,[0,7,8,1,6]⟩,.terminal⟩,⟨⟨10920672569051904,[0,2,8,1,5,6,10]⟩,.terminal⟩,⟨⟨7572041771314432,[0,2,8,12,1,6,10]⟩,.terminal⟩] .done) contractP0449H6Tight (by decide +kernel)
theorem contractP0449H6 (moves : Preserves Part0449.hole6 contractP0449H6Tight) : Reaches Part0449.hole6 :=
  underContraction moves contractP0449H6Geometry
def contractP0449H7Tight : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5819677539277722,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
theorem contractP0449H7Geometry : Reaches contractP0449H7Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,11,2,12,1,5,6,10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)) contractP0449H7Tight (by decide +kernel)
theorem contractP0449H7 (moves : Preserves Part0449.hole7 contractP0449H7Tight) : Reaches Part0449.hole7 :=
  underContraction moves contractP0449H7Geometry
def contractP0449H8Tight : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-4965130678911246,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
theorem contractP0449H8Geometry : Reaches contractP0449H8Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,7,2,1,3,5,6,10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,1) .done .done) .done)) contractP0449H8Tight (by decide +kernel)
theorem contractP0449H8 (moves : Preserves Part0449.hole8 contractP0449H8Tight) : Reaches Part0449.hole8 :=
  underContraction moves contractP0449H8Geometry
def contractP0449H9Tight : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5951095458708154,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
theorem contractP0449H9Geometry : Reaches contractP0449H9Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,7,2,12,1,5,6,10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done) contractP0449H9Tight (by decide +kernel)
theorem contractP0449H9 (moves : Preserves Part0449.hole9 contractP0449H9Tight) : Reaches Part0449.hole9 :=
  underContraction moves contractP0449H9Geometry
def contractP0449H10Tight : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5287924921195131,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
theorem contractP0449H10Geometry : Reaches contractP0449H10Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,7,2,12,1,3,5,6,10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done) contractP0449H10Tight (by decide +kernel)
theorem contractP0449H10 (moves : Preserves Part0449.hole10 contractP0449H10Tight) : Reaches Part0449.hole10 :=
  underContraction moves contractP0449H10Geometry
def contractP0449H11Tight : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-5315417775624362,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
theorem contractP0449H11Geometry : Reaches contractP0449H11Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,7,2,12,1,3,6,10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done) contractP0449H11Tight (by decide +kernel)
theorem contractP0449H11 (moves : Preserves Part0449.hole11 contractP0449H11Tight) : Reaches Part0449.hole11 :=
  underContraction moves contractP0449H11Geometry

end FifthStrict.CloudLate
