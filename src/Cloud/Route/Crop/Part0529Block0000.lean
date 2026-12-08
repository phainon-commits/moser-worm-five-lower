import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P529L198S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,1,11,5,4,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,6,2,7,1,11,4,2,0,3,1,1,6,1,0,0] [0],.land 529 198 0 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,5,4,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,7,1,11,5,2,2,6,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,7,1,11,5,4,2,2,6,1,1,7,1,0,0] [0]],[0,1,2,3,-9,-570717762058600,4,-7,-9318908156758081,-7,-11785487158688421,5,-6,-2499200915903189,-4,-3835343264870276]⟩
def localLedger : Ledger := fun key => if key = (529,198,0,0) then some [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-3835343264870276,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2499200915903189),(-11785487158688421,-9318908156758081),(0,2719696793371278),(-4305441243766195,-570717762058600)] else (none)
end FifthStrict.CloudRoute.Crop.P529L198S0O0
namespace FifthStrict.CloudRoute.Crop.P529L198S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,5,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,6,2,7,10,1,4,12,2,0,4,1,1,6,1,0,0] [0],.land 529 198 1 0,.corner [1,72057594037927936,6,0,2,7,10,1,5,0] [0],.corner [1,72057594037927936,8,0,2,7,10,1,5,4,12,2,1,5,1,1,7,1,0,0] [0]],[0,1,2,3,-7,-9318908156758081,-7,-11785487158688421,4,-6,-2499200915903189,-4,-3835343264870276]⟩
def localLedger : Ledger := fun key => if key = (529,198,1,0) then some [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-3835343264870276,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2499200915903189),(-11785487158688421,-9318908156758081),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L198S1O0
namespace FifthStrict.CloudRoute.Crop.P529L226S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-6996342021120067,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 529 226 0 0,.corner [1,72057594037927936,5,0,2,10,1,5,0] [0]],[0,1,-7,-4492236144790714]⟩
def localLedger : Ledger := fun key => if key = (529,226,0,0) then some [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(-6996342021120067,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4492236144790714),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L226S0O0
namespace FifthStrict.CloudRoute.Crop.P529L247S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,5,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,2,7,10,1,11,5,4,2,0,3,1,1,2,1,0,2,0,2,1,1,1,1,0,0] [0]],[0,1,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P529L247S8O0
namespace FifthStrict.CloudRoute.Crop.P529L262S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 529 262 5 0,.corner [1,72057594037927936,6,0,9,2,10,1,5,1,5,0] [0]],[0,1,-7,-183192021322624]⟩
def localLedger : Ledger := fun key => if key = (529,262,5,0) then some [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-183192021322624),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L262S5O0
namespace FifthStrict.CloudRoute.Crop.P529L273S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,5,4,2,0,3,1,1,2,1,0,0] [0],.land 529 273 0 0],[0,1,-9,-2755757656019590,0,-7,-2016363874957304]⟩
def localLedger : Ledger := fun key => if key = (529,273,0,0) then some [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-2016363874957304),(0,2719696793371278),(-2755757656019590,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L273S0O0
namespace FifthStrict.CloudRoute.Crop.P529L273S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,1,4,0] [0],.land 529 273 5 0,.corner [1,72057594037927936,9,0,9,2,7,10,1,11,5,4,2,2,7,1,1,7,1,2,2,5,1,1,1,1,0,0,0] [0]],[0,1,-7,-7308520018074343,2,-6,-745280886495182]⟩
def localLedger : Ledger := fun key => if key = (529,273,5,0) then some [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,-745280886495182),(-7308520018074343,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L273S5O0
namespace FifthStrict.CloudRoute.Crop.P529L631S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2039772595028458),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,5,12,2,0,3,1,1,2,1,0,0] [0],.land 529 631 0 0],[0,1,-5,-8233304297653348]⟩
def localLedger : Ledger := fun key => if key = (529,631,0,0) then some [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8233304297653348,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2039772595028458),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L631S0O0
namespace FifthStrict.CloudRoute.Crop.P529L670S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,11,5,2,1,4,1,1,10,1,0,0] [0],.land 529 670 2 0],[0,1,-5,-3959942374176899]⟩
def localLedger : Ledger := fun key => if key = (529,670,2,0) then some [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-3959942374176899,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L670S2O0
namespace FifthStrict.CloudRoute.Crop.P529L741S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.land 529 741 2 0],[0,1,0,-7,-2844598184284890,-5,-3921361297177112]⟩
def localLedger : Ledger := fun key => if key = (529,741,2,0) then some [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3921361297177112,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2844598184284890),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P529L741S2O0
namespace FifthStrict.CloudRoute.Crop.P529L741S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.land 529 741 5 0,.corner [2,45040983461394688,6,2,10,1,11,4,0,0,27016610576533248,5,0,2,10,1,4,0] [9,0,0]],[0,1,2,-7,-3342357632380089,-5,-3507050307585357]⟩
def localLedger : Ledger := fun key => if key = (529,741,5,0) then some [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3507050307585357,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3342357632380089),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P529L741S5O0
namespace FifthStrict.CloudRoute.Crop.P529L750S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(0,679924198342819),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 529 750 1 0,.corner [1,72057594037927936,7,0,2,10,1,11,8,5,2,1,4,1,1,10,1,0,0] [0]],[0,1,-7,-2279441827334137]⟩
def localLedger : Ledger := fun key => if key = (529,750,1,0) then some [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2959990855089260),(-8159090380113836,-5439393586742557),(-4305441243766195,-2279441827334137),(0,679924198342819),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L750S1O0
namespace FifthStrict.CloudRoute.Crop.P529L788S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-679924198342820,0),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,5,0,6,2,7,1,0] [0],.land 529 788 3 0],[0,1,-5,-5090417217664991]⟩
def localLedger : Ledger := fun key => if key = (529,788,3,0) then some [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-679924198342820,0),(-5090417217664991,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P529L788S3O0
namespace FifthStrict.CloudRoute.Crop.P529L964S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 529 964 2 0,.corner [1,72057594037927936,5,0,2,1,11,5,0] [0]],[0,1,-7,-2814331112485199]⟩
def localLedger : Ledger := fun key => if key = (529,964,2,0) then some [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2814331112485199),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L964S2O0
namespace FifthStrict.CloudRoute.Crop.P529L967S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 529 967 1 0,.corner [1,72057594037927936,6,0,9,2,1,11,5,1,3,0] [0]],[0,1,-7,-3074112429934797]⟩
def localLedger : Ledger := fun key => if key = (529,967,1,0) then some [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3074112429934797),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L967S1O0
namespace FifthStrict.CloudRoute.Crop.P529L1271S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 529 1271 10 0,.corner [1,72057594037927936,7,0,2,10,1,11,8,5,2,1,4,1,1,10,1,0,0] [0]],[0,1,-7,-4322111768146868]⟩
def localLedger : Ledger := fun key => if key = (529,1271,10,0) then some [(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6458161865649292,-4322111768146868),(0,1359848396685639),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P529L1271S10O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0529Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P529L198S0O0.localLedger,P529L198S0O0.packet,P529L198S0O0.box),(P529L198S1O0.localLedger,P529L198S1O0.packet,P529L198S1O0.box),(P529L226S0O0.localLedger,P529L226S0O0.packet,P529L226S0O0.box),(P529L247S8O0.localLedger,P529L247S8O0.packet,P529L247S8O0.box),(P529L262S5O0.localLedger,P529L262S5O0.packet,P529L262S5O0.box),(P529L273S0O0.localLedger,P529L273S0O0.packet,P529L273S0O0.box),(P529L273S5O0.localLedger,P529L273S5O0.packet,P529L273S5O0.box),(P529L631S0O0.localLedger,P529L631S0O0.packet,P529L631S0O0.box),(P529L670S2O0.localLedger,P529L670S2O0.packet,P529L670S2O0.box),(P529L741S2O0.localLedger,P529L741S2O0.packet,P529L741S2O0.box),(P529L741S5O0.localLedger,P529L741S5O0.packet,P529L741S5O0.box),(P529L750S1O0.localLedger,P529L750S1O0.packet,P529L750S1O0.box),(P529L788S3O0.localLedger,P529L788S3O0.packet,P529L788S3O0.box),(P529L964S2O0.localLedger,P529L964S2O0.packet,P529L964S2O0.box),(P529L967S1O0.localLedger,P529L967S1O0.packet,P529L967S1O0.box),(P529L1271S10O0.localLedger,P529L1271S10O0.packet,P529L1271S10O0.box)]
private theorem batchOK_Part0529Block0000 : CropRoute.batchPackets batchRows_Part0529Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P529L198S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L198S0O0
namespace FifthStrict.CloudRoute.Crop.P529L198S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L198S1O0
namespace FifthStrict.CloudRoute.Crop.P529L226S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L226S0O0
namespace FifthStrict.CloudRoute.Crop.P529L247S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L247S8O0
namespace FifthStrict.CloudRoute.Crop.P529L262S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L262S5O0
namespace FifthStrict.CloudRoute.Crop.P529L273S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L273S0O0
namespace FifthStrict.CloudRoute.Crop.P529L273S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L273S5O0
namespace FifthStrict.CloudRoute.Crop.P529L631S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L631S0O0
namespace FifthStrict.CloudRoute.Crop.P529L670S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L670S2O0
namespace FifthStrict.CloudRoute.Crop.P529L741S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L741S2O0
namespace FifthStrict.CloudRoute.Crop.P529L741S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L741S5O0
namespace FifthStrict.CloudRoute.Crop.P529L750S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L750S1O0
namespace FifthStrict.CloudRoute.Crop.P529L788S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L788S3O0
namespace FifthStrict.CloudRoute.Crop.P529L964S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L964S2O0
namespace FifthStrict.CloudRoute.Crop.P529L967S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L967S1O0
namespace FifthStrict.CloudRoute.Crop.P529L1271S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0529Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0529Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P529L1271S10O0
