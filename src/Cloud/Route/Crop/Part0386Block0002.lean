import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P386L992S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,10,11,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,2,5,1,6,10,11,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,8,2,5,1,10,4,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,2,5,1,10,0] [0],.corner [1,72057594037927936,6,0,8,5,1,10,4,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,0,2,5,12,1,6,10,4,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,5,1,10,0] [6,0,0]],[0,1,-7,-10763603109415486,2,-8,-2719696793371279,3,-6,-8159090380113836,0,1,-7,-10763603109415486,4,5,-7,-10763603109415486,-8,-2719696793371279,6,-6,-8159090380113836,-2,145021873916583025]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P386L992S3O0
namespace FifthStrict.CloudRoute.Crop.P386L992S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,2,5,1,10,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,2,5,1,10,0] [0],.corner [1,72057594037927936,6,0,8,5,1,10,11,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,2,5,1,6,10,11,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,0,8,5,1,10,4,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,0,2,5,12,1,6,10,4,2,0,4,1,1,2,1,0,0] [0]],[0,1,-6,-8159090380113836,2,3,-7,-10763603109415486,4,5,-7,-10763603109415486,-8,-2719696793371279,1,-6,-8159090380113836,-2,145021873916583025]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P386L992S4O0
namespace FifthStrict.CloudRoute.Crop.P386L992S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,10,0] [0],.corner [1,72057594037927936,6,0,8,5,1,10,11,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,2,5,1,6,10,11,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,0,8,5,1,10,0] [0],.corner [1,72057594037927936,7,0,2,5,12,1,6,10,0] [0]],[0,1,2,-7,-10763603109415486,3,4,-7,-10763603109415486,-8,-2719696793371279,0,-6,-8159090380113836,-2,145021873916583025]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P386L992S5O0
namespace FifthStrict.CloudRoute.Crop.P386L1140S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 386 1140 0 0,.corner [1,72057594037927936,7,11,2,12,1,6,4,10,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-6989362522561551]⟩
def localLedger : Ledger := fun key => if key = (386,1140,0,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6989362522561551),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1140S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1140S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,12,1,6,10,0] [0],.land 386 1140 1 0,.corner [1,72057594037927936,6,11,2,12,1,6,4,0] [0]],[0,1,2,-7,-5954219155409698,-5,-5233343455439221]⟩
def localLedger : Ledger := fun key => if key = (386,1140,1,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-5233343455439221,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-5954219155409698),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1140S1O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,5,1,4,0] [0],.land 386 1231 0 0],[0,1,-7,-10507790003669557]⟩
def localLedger : Ledger := fun key => if key = (386,1231,0,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-10507790003669557,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1231S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,5,1,4,0] [0],.land 386 1231 1 0],[0,1,-7,-10921946069434131]⟩
def localLedger : Ledger := fun key => if key = (386,1231,1,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-10921946069434131,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1231S1O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,8,5,1,10,4,2,0,3,1,1,8,1,0,0] [0],.land 386 1231 2 0],[0,1,-7,-11336717507051788]⟩
def localLedger : Ledger := fun key => if key = (386,1231,2,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-11336717507051788,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1231S2O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,11,8,1,4,0] [0],.land 386 1231 3 0],[0,1,-7,-10612914827611490]⟩
def localLedger : Ledger := fun key => if key = (386,1231,3,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-10612914827611490,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1231S3O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,5,1,4,0] [0],.land 386 1231 4 0],[0,1,-7,-11815404030581088]⟩
def localLedger : Ledger := fun key => if key = (386,1231,4,0) then some [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-11815404030581088,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1231S4O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,5,1,4,0] [0],.land 386 1231 5 0],[0,1,-7,-11843799766663614]⟩
def localLedger : Ledger := fun key => if key = (386,1231,5,0) then some [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-11843799766663614,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1231S5O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,5,1,4,0] [0],.land 386 1231 6 0],[0,1,-7,-10801418214190650]⟩
def localLedger : Ledger := fun key => if key = (386,1231,6,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-10801418214190650,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1231S6O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,2,8,5,1,4,2,0,3,1,1,2,1,0,0] [0],.land 386 1231 7 0],[0,1,-7,-10839360140331321]⟩
def localLedger : Ledger := fun key => if key = (386,1231,7,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-10839360140331321,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1231S7O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,8,5,1,4,10,2,0,3,1,1,8,1,0,0] [0],.land 386 1231 8 0],[0,1,-7,-10333316230649582]⟩
def localLedger : Ledger := fun key => if key = (386,1231,8,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-10333316230649582,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1231S8O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,11,7,8,1,10,4,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,11,8,1,6,10,0] [0],.corner [1,72057594037927936,5,11,7,8,1,4,0] [0],.corner [1,72057594037927936,5,11,8,1,10,4,0] [0],.corner [1,72057594037927936,6,11,8,1,6,10,4,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,4,11,8,1,4,0] [6,0,0],.corner [1,72057594037927936,7,11,7,8,1,6,10,4,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,4,11,8,1,4,0] [0]],[0,1,2,-7,-10763603109415486,3,-5,-5381801554707744,-1,57772941641565597,0,4,5,-7,-10763603109415486,6,-5,-5381801554707744,-1,57772941641565597,-6,-19037877553598949,0,1,7,-7,-10763603109415486,3,-5,-5381801554707744,-1,57772941641565597,0,4,5,-7,-10763603109415486,8,-5,-5381801554707744,-1,57772941641565597,-6,-19037877553598949,-2,159170349420639905]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P386L1231S9O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,11,7,8,2,1,4,10,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,11,7,8,1,4,0] [0],.corner [1,72057594037927936,5,11,8,1,4,10,0] [0],.corner [1,72057594037927936,5,11,8,1,6,4,0] [0],.corner [1,72057594037927936,5,11,7,8,1,4,0] [6,0,2,5,0,8,4,0,9,0,1,0,0,0,0],.corner [1,72057594037927936,6,11,8,1,6,4,10,2,0,3,1,1,8,1,0,0] [0]],[0,1,2,-5,-5381801554707744,-1,57772941641565597,0,3,4,-7,-10763603109415486,3,-5,-5381801554707744,-1,57772941641565597,-6,-19037877553598949,5,0,3,6,-7,-10763603109415486,3,-5,-5381801554707744,-1,57772941641565597,-6,-19037877553598949,-2,159170349420639905]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P386L1231S10O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0386Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P386L992S3O0.localLedger,P386L992S3O0.packet,P386L992S3O0.box),(P386L992S4O0.localLedger,P386L992S4O0.packet,P386L992S4O0.box),(P386L992S5O0.localLedger,P386L992S5O0.packet,P386L992S5O0.box),(P386L1140S0O0.localLedger,P386L1140S0O0.packet,P386L1140S0O0.box),(P386L1140S1O0.localLedger,P386L1140S1O0.packet,P386L1140S1O0.box),(P386L1231S0O0.localLedger,P386L1231S0O0.packet,P386L1231S0O0.box),(P386L1231S1O0.localLedger,P386L1231S1O0.packet,P386L1231S1O0.box),(P386L1231S2O0.localLedger,P386L1231S2O0.packet,P386L1231S2O0.box),(P386L1231S3O0.localLedger,P386L1231S3O0.packet,P386L1231S3O0.box),(P386L1231S4O0.localLedger,P386L1231S4O0.packet,P386L1231S4O0.box),(P386L1231S5O0.localLedger,P386L1231S5O0.packet,P386L1231S5O0.box),(P386L1231S6O0.localLedger,P386L1231S6O0.packet,P386L1231S6O0.box),(P386L1231S7O0.localLedger,P386L1231S7O0.packet,P386L1231S7O0.box),(P386L1231S8O0.localLedger,P386L1231S8O0.packet,P386L1231S8O0.box),(P386L1231S9O0.localLedger,P386L1231S9O0.packet,P386L1231S9O0.box),(P386L1231S10O0.localLedger,P386L1231S10O0.packet,P386L1231S10O0.box)]
private theorem batchOK_Part0386Block0002 : CropRoute.batchPackets batchRows_Part0386Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P386L992S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L992S3O0
namespace FifthStrict.CloudRoute.Crop.P386L992S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L992S4O0
namespace FifthStrict.CloudRoute.Crop.P386L992S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L992S5O0
namespace FifthStrict.CloudRoute.Crop.P386L1140S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1140S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1140S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1140S1O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1231S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1231S1O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1231S2O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1231S3O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1231S4O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1231S5O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1231S6O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1231S7O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1231S8O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1231S9O0
namespace FifthStrict.CloudRoute.Crop.P386L1231S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1231S10O0
