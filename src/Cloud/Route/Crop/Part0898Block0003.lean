import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P898L1140S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(-10878787173485114,-5439393586742557),(-7534522176590841,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.land 898 1140 2 0,.corner [1,72057594037927936,6,0,6,2,1,8,10,1,3,0] [0]],[0,1,-7,-4692647769360582]⟩
def localLedger : Ledger := fun key => if key = (898,1140,2,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(-10878787173485114,-5439393586742557),(-7534522176590841,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4692647769360582),(-5439393586742557,0),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1140S2O0
namespace FifthStrict.CloudRoute.Crop.P898L1140S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-5439393586742557,0),(-7534522176590841,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,10,0] [0],.land 898 1140 4 0],[0,1,-5,-7389149583499023]⟩
def localLedger : Ledger := fun key => if key = (898,1140,4,0) then some [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-5439393586742557,0),(-7389149583499023,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1140S4O0
namespace FifthStrict.CloudRoute.Crop.P898L1140S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-5439393586742557,0),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,10,0] [0],.land 898 1140 6 0,.corner [1,72057594037927936,6,11,2,1,8,5,10,0] [0]],[0,1,2,-7,-4376221256661829,-5,-7424805842756810]⟩
def localLedger : Ledger := fun key => if key = (898,1140,6,0) then some [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-5439393586742557,0),(-7424805842756810,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4376221256661829),(-10878787173485114,-5439393586742557),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1140S6O0
namespace FifthStrict.CloudRoute.Crop.P898L1140S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(-5439393586742557,0),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.land 898 1140 8 0,.corner [1,72057594037927936,5,0,2,1,8,10,0] [0]],[0,1,-7,-5265548155942592]⟩
def localLedger : Ledger := fun key => if key = (898,1140,8,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(-5439393586742557,0),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-5265548155942592),(-5439393586742557,0),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1140S8O0
namespace FifthStrict.CloudRoute.Crop.P898L1181S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(367860363105478894,374934600857507334),(223722768907899423,224607048626902978),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,538180155470774)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,12,1,8,10,0] [0],.corner [1,72057594037927936,7,0,6,2,7,12,1,10,2,0,3,1,1,6,1,0,0] [0],.land 898 1181 0 0,.corner [1,72057594037927936,8,0,6,2,12,1,8,10,4,1,3,0] [0],.corner [1,72057594037927936,7,0,6,2,12,1,8,10,1,5,0] [0]],[0,1,2,3,-8,-1612499795349168,4,-7,-10049902904659305,-7,-11716720434970205,-6,-13794301559518372]⟩
def localLedger : Ledger := fun key => if key = (898,1181,0,0) then some [(70742377520284405,75458536021636699),(367860363105478894,374934600857507334),(223722768907899423,224607048626902978),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-13794301559518372,-10878787173485114),(-11716720434970205,-10049902904659305),(-5439393586742557,-1612499795349168),(0,538180155470774)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1181S0O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,5,6,7,1,10,1,4,0] [0],.land 898 1212 0 0],[0,1,-7,-11689252800698887]⟩
def localLedger : Ledger := fun key => if key = (898,1212,0,0) then some [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-11689252800698887,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1212S0O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,5,6,2,7,1,10,2,0,4,1,1,5,1,0,0] [0],.land 898 1212 1 0],[0,1,-7,-12074155645011883]⟩
def localLedger : Ledger := fun key => if key = (898,1212,1,0) then some [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-12074155645011883,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1212S1O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-5919981710178518),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,5,6,2,7,1,10,2,1,4,1,1,6,1,0,0] [0],.land 898 1212 2 0,.corner [1,72057594037927936,7,11,5,6,2,7,1,10,2,1,5,1,1,6,1,0,0] [0]],[0,1,2,-9,1784009118950424,-7,-11865699510643621]⟩
def localLedger : Ledger := fun key => if key = (898,1212,2,0) then some [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-5919981710178518),(-21757574346970227,-16318180760227671),(-11865699510643621,-8610882487532389),(-8159090380113836,-5439393586742557),(0,1784009118950424)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1212S2O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,7,1,10,0] [6,0,9,0,10,5,1,0,0,0,0],.corner [1,72057594037927936,6,11,6,2,7,1,10,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,11,2,7,1,10,0] [0],.corner [1,72057594037927936,6,11,6,2,7,1,10,1,3,0] [0],.land 898 1212 3 0,.corner [1,72057594037927936,8,11,0,6,2,7,12,1,10,1,7,0] [0],.corner [1,72057594037927936,7,11,6,2,7,1,4,10,2,0,3,1,1,6,1,0,0] [0]],[0,1,2,-6,-13598483966856393,-2,357249006477436233,3,3,3,4,3,-9,191553584534786,5,-8,-5760062130002322,-8,-6967008815739106,-7,-8778311189583276,1,-6,-14785818376935901,-6,-15264174156108568,6,-5,-6174439412580592,-4,-16829213217144655]⟩
def localLedger : Ledger := fun key => if key = (898,1212,3,0) then some [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(219301370312881648,222838489188895868),(-16829213217144655,-16318180760227671),(-6458161865649292,-6174439412580592),(-15264174156108568,-14785818376935901),(-8778311189583276,-8610882487532389),(-6967008815739106,-5760062130002322),(0,191553584534786)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1212S3O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,6,7,1,10,2,0,3,1,1,2,1,0,0] [0],.land 898 1212 4 0],[0,1,-7,-11982129450514164]⟩
def localLedger : Ledger := fun key => if key = (898,1212,4,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11982129450514164,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1212S4O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,6,7,1,4,10,2,0,3,1,1,6,1,0,0] [0],.land 898 1212 5 0],[0,1,-7,-12331961143232960]⟩
def localLedger : Ledger := fun key => if key = (898,1212,5,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12331961143232960,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1212S5O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,6,7,12,1,10,4,2,0,4,1,1,2,1,0,0] [0],.land 898 1212 6 0],[0,1,-7,-11660367072976903]⟩
def localLedger : Ledger := fun key => if key = (898,1212,6,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11660367072976903,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1212S6O0
namespace FifthStrict.CloudRoute.Crop.P898L1216S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,2,12,1,8,5,10,2,0,3,1,1,2,1,0,0] [0],.land 898 1216 5 0],[0,1,0,-7,-1648274229061178,-5,-5236927600166668]⟩
def localLedger : Ledger := fun key => if key = (898,1216,5,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-5236927600166668,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-1648274229061178),(-10878787173485114,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1216S5O0
namespace FifthStrict.CloudRoute.Crop.P898L1216S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,1,8,5,10,2,0,3,1,1,2,1,0,0] [0],.land 898 1216 6 0],[0,1,0,-7,-1699249212235489,-5,-5218052113408433]⟩
def localLedger : Ledger := fun key => if key = (898,1216,6,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-5218052113408433,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-1699249212235489),(-10878787173485114,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1216S6O0
namespace FifthStrict.CloudRoute.Crop.P898L1216S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,12,1,8,5,4,2,0,3,1,1,2,1,0,0] [0],.land 898 1216 11 0,.corner [1,72057594037927936,7,0,2,12,1,8,5,4,1,4,0] [0]],[0,1,2,-7,-1282168328728916,-5,-6011019274486036]⟩
def localLedger : Ledger := fun key => if key = (898,1216,11,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6011019274486036,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-1282168328728916),(-5439393586742557,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1216S11O0
namespace FifthStrict.CloudRoute.Crop.P898L1216S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 898 1216 15 0,.corner [1,72057594037927936,7,0,2,12,1,8,5,11,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-425572150388002]⟩
def localLedger : Ledger := fun key => if key = (898,1216,15,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-425572150388002),(-5439393586742557,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L1216S15O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0898Block0003 : List (Ledger × CropRoute.Packet × Box) := [(P898L1140S2O0.localLedger,P898L1140S2O0.packet,P898L1140S2O0.box),(P898L1140S4O0.localLedger,P898L1140S4O0.packet,P898L1140S4O0.box),(P898L1140S6O0.localLedger,P898L1140S6O0.packet,P898L1140S6O0.box),(P898L1140S8O0.localLedger,P898L1140S8O0.packet,P898L1140S8O0.box),(P898L1181S0O0.localLedger,P898L1181S0O0.packet,P898L1181S0O0.box),(P898L1212S0O0.localLedger,P898L1212S0O0.packet,P898L1212S0O0.box),(P898L1212S1O0.localLedger,P898L1212S1O0.packet,P898L1212S1O0.box),(P898L1212S2O0.localLedger,P898L1212S2O0.packet,P898L1212S2O0.box),(P898L1212S3O0.localLedger,P898L1212S3O0.packet,P898L1212S3O0.box),(P898L1212S4O0.localLedger,P898L1212S4O0.packet,P898L1212S4O0.box),(P898L1212S5O0.localLedger,P898L1212S5O0.packet,P898L1212S5O0.box),(P898L1212S6O0.localLedger,P898L1212S6O0.packet,P898L1212S6O0.box),(P898L1216S5O0.localLedger,P898L1216S5O0.packet,P898L1216S5O0.box),(P898L1216S6O0.localLedger,P898L1216S6O0.packet,P898L1216S6O0.box),(P898L1216S11O0.localLedger,P898L1216S11O0.packet,P898L1216S11O0.box),(P898L1216S15O0.localLedger,P898L1216S15O0.packet,P898L1216S15O0.box)]
private theorem batchOK_Part0898Block0003 : CropRoute.batchPackets batchRows_Part0898Block0003 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P898L1140S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1140S2O0
namespace FifthStrict.CloudRoute.Crop.P898L1140S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1140S4O0
namespace FifthStrict.CloudRoute.Crop.P898L1140S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1140S6O0
namespace FifthStrict.CloudRoute.Crop.P898L1140S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1140S8O0
namespace FifthStrict.CloudRoute.Crop.P898L1181S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1181S0O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1212S0O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1212S1O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1212S2O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1212S3O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1212S4O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1212S5O0
namespace FifthStrict.CloudRoute.Crop.P898L1212S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1212S6O0
namespace FifthStrict.CloudRoute.Crop.P898L1216S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1216S5O0
namespace FifthStrict.CloudRoute.Crop.P898L1216S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1216S6O0
namespace FifthStrict.CloudRoute.Crop.P898L1216S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1216S11O0
namespace FifthStrict.CloudRoute.Crop.P898L1216S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0003 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0003 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L1216S15O0
