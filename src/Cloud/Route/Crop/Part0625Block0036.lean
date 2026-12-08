import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P625L5215S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(0,3537118876014220),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,12854569662213888,5,0,2,3,5,12,0,59203024375714048,4,0,2,3,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P625L5215S2O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5215 3 0,.corner [1,72057594037927936,6,0,9,2,3,5,12,1,3,0] [0]],[0,1,-7,-9330332167716854]⟩
def localLedger : Ledger := fun key => if key = (625,5215,3,0) then some [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-9330332167716854),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5215S3O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,7,3,4,0] [0],.land 625 5215 4 0],[0,1,-7,-11384008906018880]⟩
def localLedger : Ledger := fun key => if key = (625,5215,4,0) then some [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-11384008906018880,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5215S4O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,7,3,4,12,1,1,0] [0],.land 625 5215 5 0],[0,1,-7,-11649675887749496]⟩
def localLedger : Ledger := fun key => if key = (625,5215,5,0) then some [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-11649675887749496,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5215S5O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5215 6 0,.corner [1,72057594037927936,5,0,2,3,5,12,0] [0]],[0,1,-7,-9734040602921869]⟩
def localLedger : Ledger := fun key => if key = (625,5215,6,0) then some [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-9734040602921869),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5215S6O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(0,3537118876014220),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5215 7 0,.corner [1,72057594037927936,6,0,6,2,3,5,12,1,3,0] [0],.corner [1,72057594037927936,6,0,2,10,3,5,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,-339774614318922,2,-7,-9396310983121743]⟩
def localLedger : Ledger := fun key => if key = (625,5215,7,0) then some [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(0,3537118876014220),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-9396310983121743),(2719696793371278,5439393586742556),(-2152720621883098,-339774614318922)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5215S7O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5215 8 0,.corner [1,72057594037927936,5,0,2,3,5,12,0] [0]],[0,1,-7,-9330332167716854]⟩
def localLedger : Ledger := fun key => if key = (625,5215,8,0) then some [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-9330332167716854),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5215S8O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5215 9 0,.corner [1,72057594037927936,5,0,2,3,5,12,0] [0]],[0,1,-7,-8885182689604687]⟩
def localLedger : Ledger := fun key => if key = (625,5215,9,0) then some [(63668139768255964,64847179393594037),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-10763603109415486,-8885182689604687),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5215S9O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17848010206499012,18017991256084717),(-5919981710178518,-5650891632443131),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5218 0 0,.corner [1,72057594037927936,7,0,7,2,1,3,5,12,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,0,2,1,3,5,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,-383986992292773,2,-7,-9766248906304942]⟩
def localLedger : Ledger := fun key => if key = (625,5218,0,0) then some [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17848010206499012,18017991256084717),(-5919981710178518,-5650891632443131),(8159090380113834,9518938776799473),(-10763603109415486,-9766248906304942),(1359848396685639,2719696793371278),(-2152720621883098,-383986992292773)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5218S0O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-5919981710178518,-5650891632443131),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5218 1 0,.corner [1,72057594037927936,7,0,7,2,1,3,5,12,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,0,2,1,3,5,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,-343825692255734,2,-7,-9749887509002690]⟩
def localLedger : Ledger := fun key => if key = (625,5218,1,0) then some [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-5919981710178518,-5650891632443131),(8159090380113834,9518938776799473),(-10763603109415486,-9749887509002690),(1359848396685639,2719696793371278),(-2152720621883098,-343825692255734)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5218S1O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5218 2 0,.corner [1,72057594037927936,7,0,9,2,1,3,5,12,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,-9277065032476197]⟩
def localLedger : Ledger := fun key => if key = (625,5218,2,0) then some [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9277065032476197),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5218S2O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,3,4,12,2,0,4,1,1,6,1,0,0] [0],.land 625 5218 3 0,.corner [1,72057594037927936,7,0,2,7,1,3,4,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,1,3,5,12,0] [0]],[0,1,2,-9,-766336115473065,3,-7,-9268265359092285,-7,-10667587806511828]⟩
def localLedger : Ledger := fun key => if key = (625,5218,3,0) then some [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10667587806511828,-9268265359092285),(0,2719696793371278),(-2152720621883098,-766336115473065)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5218S3O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5218 4 0,.corner [1,72057594037927936,7,0,9,2,1,3,5,12,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,-8879375568101171]⟩
def localLedger : Ledger := fun key => if key = (625,5218,4,0) then some [(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8879375568101171),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5218S4O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,10,3,4,12,0] [0],.land 625 5218 5 0,.corner [1,72057594037927936,7,0,2,7,10,3,5,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,10,3,5,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-9,-263673868679526,3,-7,-9344641364740906,-7,-10669231440231833]⟩
def localLedger : Ledger := fun key => if key = (625,5218,5,0) then some [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10669231440231833,-9344641364740906),(2719696793371278,5439393586742556),(-2152720621883098,-263673868679526)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5218S5O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5218 6 0,.corner [1,72057594037927936,6,0,2,10,3,5,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-9304414492293292]⟩
def localLedger : Ledger := fun key => if key = (625,5218,6,0) then some [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-9304414492293292),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5218S6O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5218 7 0,.corner [1,72057594037927936,6,0,2,10,3,5,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-9277065032476197]⟩
def localLedger : Ledger := fun key => if key = (625,5218,7,0) then some [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9277065032476197),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5218S7O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0625Block0036 : List (Ledger × CropRoute.Packet × Box) := [(P625L5215S2O0.localLedger,P625L5215S2O0.packet,P625L5215S2O0.box),(P625L5215S3O0.localLedger,P625L5215S3O0.packet,P625L5215S3O0.box),(P625L5215S4O0.localLedger,P625L5215S4O0.packet,P625L5215S4O0.box),(P625L5215S5O0.localLedger,P625L5215S5O0.packet,P625L5215S5O0.box),(P625L5215S6O0.localLedger,P625L5215S6O0.packet,P625L5215S6O0.box),(P625L5215S7O0.localLedger,P625L5215S7O0.packet,P625L5215S7O0.box),(P625L5215S8O0.localLedger,P625L5215S8O0.packet,P625L5215S8O0.box),(P625L5215S9O0.localLedger,P625L5215S9O0.packet,P625L5215S9O0.box),(P625L5218S0O0.localLedger,P625L5218S0O0.packet,P625L5218S0O0.box),(P625L5218S1O0.localLedger,P625L5218S1O0.packet,P625L5218S1O0.box),(P625L5218S2O0.localLedger,P625L5218S2O0.packet,P625L5218S2O0.box),(P625L5218S3O0.localLedger,P625L5218S3O0.packet,P625L5218S3O0.box),(P625L5218S4O0.localLedger,P625L5218S4O0.packet,P625L5218S4O0.box),(P625L5218S5O0.localLedger,P625L5218S5O0.packet,P625L5218S5O0.box),(P625L5218S6O0.localLedger,P625L5218S6O0.packet,P625L5218S6O0.box),(P625L5218S7O0.localLedger,P625L5218S7O0.packet,P625L5218S7O0.box)]
private theorem batchOK_Part0625Block0036 : CropRoute.batchPackets batchRows_Part0625Block0036 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P625L5215S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5215S2O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5215S3O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5215S4O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5215S5O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5215S6O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5215S7O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5215S8O0
namespace FifthStrict.CloudRoute.Crop.P625L5215S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5215S9O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5218S0O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5218S1O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5218S2O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5218S3O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5218S4O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5218S5O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5218S6O0
namespace FifthStrict.CloudRoute.Crop.P625L5218S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0036 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0036 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5218S7O0
