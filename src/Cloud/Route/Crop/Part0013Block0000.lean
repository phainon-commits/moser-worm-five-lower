import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P13L114S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-5439393586742557,-4759469388399738),(-5381801554707744,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,2,9,5,10,1,4,7,0,8,2,1,5,1,1,5,1,0,2,1,5,1,1,0,1,0,0] [0],.land 13 114 0 0,.corner [1,72057594037927936,6,0,2,10,1,11,4,0] [0]],[0,1,-7,4407708263528583,2,-5,1452062121071842]⟩
def localLedger : Ledger := fun key => if key = (13,114,0,0) then some [(9432317002704587,11790396253380733),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,1452062121071842),(-21757574346970227,-19037877553598949),(4407708263528583,6458161865649291),(-5439393586742557,-4759469388399738),(-5381801554707744,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P13L114S0O0
namespace FifthStrict.CloudRoute.Crop.P13L114S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 13 114 1 0,.corner [1,72057594037927936,8,2,9,10,1,6,4,7,0,2,3,7,1,1,6,1,0,0] [0]],[0,1,-7,7306466376644262]⟩
def localLedger : Ledger := fun key => if key = (13,114,1,0) then some [(9432317002704587,14148475504056880),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,7306466376644262),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P13L114S1O0
namespace FifthStrict.CloudRoute.Crop.P13L260S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,4,12,0] [0],.land 13 260 0 0,.corner [1,72057594037927936,6,0,9,2,10,1,4,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,249553462551853,2,-5,4151440474364275]⟩
def localLedger : Ledger := fun key => if key = (13,260,0,0) then some [(0,9432317002704587),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P13L260S0O0
namespace FifthStrict.CloudRoute.Crop.P13L260S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,7,12,0] [0],.corner [1,72057594037927936,7,9,5,10,1,6,4,12,2,0,4,1,1,5,1,0,0] [9,0,0]],[0,1,-2,99039328528398163]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L260S2O0
namespace FifthStrict.CloudRoute.Crop.P13L424S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,10,1,6,7,8,2,0,3,1,1,2,1,0,0] [0],.land 13 424 1 0,.corner [1,72057594037927936,6,10,1,4,0,9,2,2,0,3,1,1,1,1,0,0] [0]],[0,1,2,-7,10577692355069811,2,-5,3652071259618270,-5,337162526535047]⟩
def localLedger : Ledger := fun key => if key = (13,424,1,0) then some [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(337162526535047,3652071259618270),(-21757574346970227,-16318180760227671),(8610882487532388,10577692355069811),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P13L424S1O0
namespace FifthStrict.CloudRoute.Crop.P13L424S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,10,1,6,7,0,2,0,3,1,1,2,1,0,0] [0],.land 13 424 2 0,.corner [1,72057594037927936,6,10,1,4,0,9,2,2,0,3,1,1,1,1,0,0] [0]],[0,1,2,-7,11459958330710797,-5,147089004981801]⟩
def localLedger : Ledger := fun key => if key = (13,424,2,0) then some [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(147089004981801,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,11459958330710797),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P13L424S2O0
namespace FifthStrict.CloudRoute.Crop.P13L424S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,8,9,2,10,1,6,7,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,10,1,4,0,9,2,2,0,3,1,1,1,1,0,0] [0],.land 13 424 3 0],[0,1,1,2,-9,-3074311308894342,1,-7,10517354208126211,-6,-18885537351451634,1,-5,3386665846954012,-5,2937928621234695,1,-4,-15175002883486631]⟩
def localLedger : Ledger := fun key => if key = (13,424,3,0) then some [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-15175002883486631),(2937928621234695,3386665846954012),(-18885537351451634,-16318180760227671),(8610882487532388,10517354208126211),(-5439393586742557,0),(-3074311308894342,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P13L424S3O0
namespace FifthStrict.CloudRoute.Crop.P13L424S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,6,7,1,3,0] [0],.land 13 424 4 0],[0,1,-5,349073646829516]⟩
def localLedger : Ledger := fun key => if key = (13,424,4,0) then some [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(349073646829516,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P13L424S4O0
namespace FifthStrict.CloudRoute.Crop.P13L479S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(99039328528398163,106113566280426603),(8842797190035550,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,5381801554707742),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 13 479 0 0,.corner [1,72057594037927936,9,9,2,3,10,1,6,4,7,12,2,0,5,1,1,2,1,2,2,5,1,1,10,1,0,0,0] [0]],[0,1,-7,11686235749236519]⟩
def localLedger : Ledger := fun key => if key = (13,479,0,0) then some [(1179039625338073,2358079250676146),(99039328528398163,106113566280426603),(8842797190035550,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,5381801554707742),(-13598483966856393,-10878787173485114),(8610882487532388,11686235749236519),(-10878787173485114,-5439393586742557),(-1614540466412324,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P13L479S0O0
namespace FifthStrict.CloudRoute.Crop.P13L786S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 13 786 0 0,.corner [1,72057594037927936,7,9,2,10,1,6,7,8,2,0,4,1,1,2,1,0,0] [0]],[0,1,-7,10684584031217554]⟩
def localLedger : Ledger := fun key => if key = (13,786,0,0) then some [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,10684584031217554),(-8159090380113836,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P13L786S0O0
namespace FifthStrict.CloudRoute.Crop.P13L786S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3229080932824645,3767261088295419),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 13 786 1 0,.corner [1,72057594037927936,7,9,2,10,1,6,7,8,2,0,4,1,1,2,1,0,0] [0]],[0,1,-7,10168598335286402]⟩
def localLedger : Ledger := fun key => if key = (13,786,1,0) then some [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3229080932824645,3767261088295419),(-21757574346970227,-16318180760227671),(8610882487532388,10168598335286402),(-8159090380113836,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P13L786S1O0
namespace FifthStrict.CloudRoute.Crop.P13L786S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 13 786 2 0,.corner [1,72057594037927936,7,9,2,10,1,6,7,8,2,0,4,1,1,2,1,0,0] [0]],[0,1,-7,9898047289831896]⟩
def localLedger : Ledger := fun key => if key = (13,786,2,0) then some [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,9898047289831896),(-10878787173485114,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P13L786S2O0
namespace FifthStrict.CloudRoute.Crop.P13L786S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,5,10,1,7,4,12,2,3,7,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,7,4,8,12,2,2,5,1,1,7,1,0,0] [6,2,0,9,0,1,0,8,0,4,5,0,0,0,0],.corner [1,72057594037927936,9,9,2,5,10,1,6,7,4,12,2,0,5,1,1,2,1,2,2,5,1,1,10,1,0,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0]],[0,1,2,3,-1,17685594380071100,-6,-13598483966856393,-2,88427971900355503]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L786S3O0
namespace FifthStrict.CloudRoute.Crop.P13L786S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,7,12,0] [0],.corner [1,72057594037927936,5,9,2,1,7,4,0] [0],.corner [1,72057594037927936,5,9,2,1,6,7,0] [0],.land 13 786 4 0],[0,1,-6,-13598483966856393,2,-2,95502209652383943,3,2,-7,10834494811581880,-5,2246288848893227]⟩
def localLedger : Ledger := fun key => if key = (13,786,4,0) then some [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2246288848893227,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10834494811581880),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P13L786S4O0
namespace FifthStrict.CloudRoute.Crop.P13L786S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,7,8,0] [0],.corner [1,72057594037927936,5,9,2,1,4,8,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,9,2,10,1,4,7,8,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,2,1,4,7,8,0] [0]],[0,0,0,1,-5,3767261088295419,-8,-8159090380113836,-5,3229080932824645,2,-1,17685594380071100,3,-4,-13598483966856393,4,-2,95502209652383943]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L786S5O0
namespace FifthStrict.CloudRoute.Crop.P13L786S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,7,12,0] [0],.corner [1,72057594037927936,8,9,2,5,10,1,7,8,12,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,9,2,1,7,8,12,1,2,0] [0],.corner [1,72057594037927936,5,9,2,1,7,8,0] [0],.corner [1,72057594037927936,7,9,2,5,10,1,7,12,1,5,0] [0],.corner [1,72057594037927936,6,9,2,1,6,7,12,0] [0],.corner [1,72057594037927936,5,9,2,1,7,0,0] [0],.corner [1,72057594037927936,6,9,2,1,7,8,12,1,2,0] [6,0,0],.corner [1,72057594037927936,5,9,2,5,1,7,0] [0],.corner [1,72057594037927936,8,9,2,5,10,1,6,7,12,1,7,0] [0]],[0,1,-5,3229080932824645,2,-1,17685594380071100,3,4,5,-6,-13598483966856393,-5,3229080932824645,2,-1,17685594380071100,-4,-13598483966856393,4,0,6,7,-8,-8159090380113836,-5,2690900777353871,-6,-13598483966856393,8,0,7,-8,-8159090380113836,-5,3767261088295419,9,-6,-13598483966856393,-5,3229080932824645,2,-1,17685594380071100,0,3,0,7,-8,-8159090380113836,-5,3767261088295419,6,7,-8,-8159090380113836,10,7,-8,-8159090380113836,-5,3767261088295419,-6,-13598483966856393,-5,3229080932824645,2,-1,17685594380071100,-4,-13598483966856393,-2,88427971900355503]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P13L786S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0013Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P13L114S0O0.localLedger,P13L114S0O0.packet,P13L114S0O0.box),(P13L114S1O0.localLedger,P13L114S1O0.packet,P13L114S1O0.box),(P13L260S0O0.localLedger,P13L260S0O0.packet,P13L260S0O0.box),(P13L260S2O0.localLedger,P13L260S2O0.packet,P13L260S2O0.box),(P13L424S1O0.localLedger,P13L424S1O0.packet,P13L424S1O0.box),(P13L424S2O0.localLedger,P13L424S2O0.packet,P13L424S2O0.box),(P13L424S3O0.localLedger,P13L424S3O0.packet,P13L424S3O0.box),(P13L424S4O0.localLedger,P13L424S4O0.packet,P13L424S4O0.box),(P13L479S0O0.localLedger,P13L479S0O0.packet,P13L479S0O0.box),(P13L786S0O0.localLedger,P13L786S0O0.packet,P13L786S0O0.box),(P13L786S1O0.localLedger,P13L786S1O0.packet,P13L786S1O0.box),(P13L786S2O0.localLedger,P13L786S2O0.packet,P13L786S2O0.box),(P13L786S3O0.localLedger,P13L786S3O0.packet,P13L786S3O0.box),(P13L786S4O0.localLedger,P13L786S4O0.packet,P13L786S4O0.box),(P13L786S5O0.localLedger,P13L786S5O0.packet,P13L786S5O0.box),(P13L786S6O0.localLedger,P13L786S6O0.packet,P13L786S6O0.box)]
private theorem batchOK_Part0013Block0000 : CropRoute.batchPackets batchRows_Part0013Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P13L114S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L114S0O0
namespace FifthStrict.CloudRoute.Crop.P13L114S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L114S1O0
namespace FifthStrict.CloudRoute.Crop.P13L260S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L260S0O0
namespace FifthStrict.CloudRoute.Crop.P13L260S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L260S2O0
namespace FifthStrict.CloudRoute.Crop.P13L424S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L424S1O0
namespace FifthStrict.CloudRoute.Crop.P13L424S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L424S2O0
namespace FifthStrict.CloudRoute.Crop.P13L424S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L424S3O0
namespace FifthStrict.CloudRoute.Crop.P13L424S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L424S4O0
namespace FifthStrict.CloudRoute.Crop.P13L479S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L479S0O0
namespace FifthStrict.CloudRoute.Crop.P13L786S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L786S0O0
namespace FifthStrict.CloudRoute.Crop.P13L786S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L786S1O0
namespace FifthStrict.CloudRoute.Crop.P13L786S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L786S2O0
namespace FifthStrict.CloudRoute.Crop.P13L786S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L786S3O0
namespace FifthStrict.CloudRoute.Crop.P13L786S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L786S4O0
namespace FifthStrict.CloudRoute.Crop.P13L786S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L786S5O0
namespace FifthStrict.CloudRoute.Crop.P13L786S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0013Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0013Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P13L786S6O0
