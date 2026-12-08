import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P625L8313S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(8842797190035550,10611356628042660),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.corner [3,8160854162017280,5,0,2,1,3,4,0,48937218483476480,5,0,6,7,3,5,0,14959521392434176,6,0,9,2,1,11,5,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P625L8313S9O0
namespace FifthStrict.CloudRoute.Crop.P625L8313S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(8842797190035550,10611356628042660),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,3,11,5,0] [0],.corner [1,72057594037927936,7,0,9,7,1,3,11,4,2,0,3,1,1,9,1,0,0] [0],.land 625 8313 10 0,.corner [1,72057594037927936,7,0,9,2,1,3,11,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,3,-7,-9809438066443455,-7,-10606408026869865,-5,-6012019433891282]⟩
def localLedger : Ledger := fun key => if key = (625,8313,10,0) then some [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(8842797190035550,10611356628042660),(17678029156913308,18017991256084717),(-6012019433891282,-5381801554707744),(8839014578456653,9518938776799473),(-10606408026869865,-9809438066443455),(2719696793371278,3399620991714097),(-1614540466412324,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8313S10O0
namespace FifthStrict.CloudRoute.Crop.P625L8313S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(8842797190035550,10611356628042660),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,3,11,5,0] [0],.land 625 8313 11 0,.corner [1,72057594037927936,7,0,9,2,1,3,11,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-7,-9736366622057413,-5,-6292794010787889]⟩
def localLedger : Ledger := fun key => if key = (625,8313,11,0) then some [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(8842797190035550,10611356628042660),(17678029156913308,18017991256084717),(-6292794010787889,-5381801554707744),(8839014578456653,9518938776799473),(-10763603109415486,-9736366622057413),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8313S11O0
namespace FifthStrict.CloudRoute.Crop.P625L8313S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(8842797190035550,10611356628042660),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,3,11,5,0] [0],.land 625 8313 12 0],[0,1,-5,-6413685036305321]⟩
def localLedger : Ledger := fun key => if key = (625,8313,12,0) then some [(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(8842797190035550,10611356628042660),(17678029156913308,18017991256084717),(-6413685036305321,-5381801554707744),(8839014578456653,9518938776799473),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8313S12O0
namespace FifthStrict.CloudRoute.Crop.P625L8313S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-9687242798473938,-9149062643003164),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,3,5,0] [0],.land 625 8313 17 0],[0,1,-5,-6081677510047747]⟩
def localLedger : Ledger := fun key => if key = (625,8313,17,0) then some [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6081677510047747,-5381801554707744),(8839014578456653,9518938776799473),(-9687242798473938,-9149062643003164),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8313S17O0
namespace FifthStrict.CloudRoute.Crop.P625L8313S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,3,11,5,2,2,5,1,1,3,1,0,0] [0],.land 625 8313 18 0],[0,1,-5,-6284962791467847]⟩
def localLedger : Ledger := fun key => if key = (625,8313,18,0) then some [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6284962791467847,-5381801554707744),(8839014578456653,9518938776799473),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8313S18O0
namespace FifthStrict.CloudRoute.Crop.P625L8315S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-11839963420357035,-11301783264886261),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 625 8315 1 0,.corner [1,72057594037927936,7,0,9,6,7,1,3,4,1,6,0] [0]],[0,1,-5,-5614783932358694]⟩
def localLedger : Ledger := fun key => if key = (625,8315,1,0) then some [(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5614783932358694),(9518938776799473,10198862975142293),(-11839963420357035,-11301783264886261),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8315S1O0
namespace FifthStrict.CloudRoute.Crop.P625L8316S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 625 8316 5 0,.corner [3,21213650129574144,5,0,2,7,3,5,0,38081222803251200,5,0,6,7,3,5,0,12762721105102592,6,5,0,6,7,1,3,0] [0]],[0,1,-5,-5407937564641239]⟩
def localLedger : Ledger := fun key => if key = (625,8316,5,0) then some [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5407937564641239),(9518938776799473,10198862975142293),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8316S5O0
namespace FifthStrict.CloudRoute.Crop.P625L8316S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-11301783264886261,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 625 8316 6 0,.corner [3,21213650129574144,5,0,2,7,3,5,0,38081222803251200,5,0,6,7,3,5,0,12762721105102592,6,5,0,6,7,1,3,0] [0]],[0,1,-5,-5407937564641239]⟩
def localLedger : Ledger := fun key => if key = (625,8316,6,0) then some [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5407937564641239),(9518938776799473,10198862975142293),(-11301783264886261,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8316S6O0
namespace FifthStrict.CloudRoute.Crop.P625L8316S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-9687242798473938,-9149062643003164),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,3,11,5,2,2,5,1,1,3,1,0,0] [0],.land 625 8316 15 0],[0,1,-5,-6110658353793861]⟩
def localLedger : Ledger := fun key => if key = (625,8316,15,0) then some [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6110658353793861,-5381801554707744),(9518938776799473,10198862975142293),(-9687242798473938,-9149062643003164),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8316S15O0
namespace FifthStrict.CloudRoute.Crop.P625L8316S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,3,11,5,2,2,5,1,1,3,1,0,0] [0],.land 625 8316 16 0],[0,1,-5,-6300156135170745]⟩
def localLedger : Ledger := fun key => if key = (625,8316,16,0) then some [(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6300156135170745,-5381801554707744),(9518938776799473,10198862975142293),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8316S16O0
namespace FifthStrict.CloudRoute.Crop.P625L8317S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-11839963420357035,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,7,3,11,4,2,2,5,1,1,3,1,0,0] [0],.land 625 8317 1 0],[0,1,-7,-11570110612988756]⟩
def localLedger : Ledger := fun key => if key = (625,8317,1,0) then some [(63668139768255964,64847179393594037),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-11570110612988756,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8317S1O0
namespace FifthStrict.CloudRoute.Crop.P625L8317S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(314803579965265592,316572139403272702),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-11839963420357035,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,7,3,11,4,2,2,6,1,1,7,1,0,0] [0],.land 625 8317 2 0],[0,1,-7,-11698482657919205]⟩
def localLedger : Ledger := fun key => if key = (625,8317,2,0) then some [(63668139768255964,64847179393594037),(314803579965265592,316572139403272702),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-11698482657919205,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8317S2O0
namespace FifthStrict.CloudRoute.Crop.P625L8317S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 625 8317 3 0,.corner [1,72057594037927936,7,0,9,2,7,3,11,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,-9793222946057100]⟩
def localLedger : Ledger := fun key => if key = (625,8317,3,0) then some [(63668139768255964,64847179393594037),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-10763603109415486,-9793222946057100),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8317S3O0
namespace FifthStrict.CloudRoute.Crop.P625L8317S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,64847179393594037),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 625 8317 4 0,.corner [1,72057594037927936,7,0,9,2,7,3,11,5,2,2,6,1,1,7,1,0,0] [0]],[0,1,-7,-9793222946057100]⟩
def localLedger : Ledger := fun key => if key = (625,8317,4,0) then some [(63668139768255964,64847179393594037),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-10763603109415486,-9793222946057100),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8317S4O0
namespace FifthStrict.CloudRoute.Crop.P625L8327S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(321877817717294032,325414936593308252),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 625 8327 0 0,.corner [1,72057594037927936,5,0,9,2,3,5,0] [0]],[0,1,-7,-6685236241165073]⟩
def localLedger : Ledger := fun key => if key = (625,8327,0,0) then some [(62489100142917890,63668139768255964),(321877817717294032,325414936593308252),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6685236241165073),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8327S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0625Block0051 : List (Ledger × CropRoute.Packet × Box) := [(P625L8313S9O0.localLedger,P625L8313S9O0.packet,P625L8313S9O0.box),(P625L8313S10O0.localLedger,P625L8313S10O0.packet,P625L8313S10O0.box),(P625L8313S11O0.localLedger,P625L8313S11O0.packet,P625L8313S11O0.box),(P625L8313S12O0.localLedger,P625L8313S12O0.packet,P625L8313S12O0.box),(P625L8313S17O0.localLedger,P625L8313S17O0.packet,P625L8313S17O0.box),(P625L8313S18O0.localLedger,P625L8313S18O0.packet,P625L8313S18O0.box),(P625L8315S1O0.localLedger,P625L8315S1O0.packet,P625L8315S1O0.box),(P625L8316S5O0.localLedger,P625L8316S5O0.packet,P625L8316S5O0.box),(P625L8316S6O0.localLedger,P625L8316S6O0.packet,P625L8316S6O0.box),(P625L8316S15O0.localLedger,P625L8316S15O0.packet,P625L8316S15O0.box),(P625L8316S16O0.localLedger,P625L8316S16O0.packet,P625L8316S16O0.box),(P625L8317S1O0.localLedger,P625L8317S1O0.packet,P625L8317S1O0.box),(P625L8317S2O0.localLedger,P625L8317S2O0.packet,P625L8317S2O0.box),(P625L8317S3O0.localLedger,P625L8317S3O0.packet,P625L8317S3O0.box),(P625L8317S4O0.localLedger,P625L8317S4O0.packet,P625L8317S4O0.box),(P625L8327S0O0.localLedger,P625L8327S0O0.packet,P625L8327S0O0.box)]
private theorem batchOK_Part0625Block0051 : CropRoute.batchPackets batchRows_Part0625Block0051 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P625L8313S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8313S9O0
namespace FifthStrict.CloudRoute.Crop.P625L8313S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8313S10O0
namespace FifthStrict.CloudRoute.Crop.P625L8313S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8313S11O0
namespace FifthStrict.CloudRoute.Crop.P625L8313S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8313S12O0
namespace FifthStrict.CloudRoute.Crop.P625L8313S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8313S17O0
namespace FifthStrict.CloudRoute.Crop.P625L8313S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8313S18O0
namespace FifthStrict.CloudRoute.Crop.P625L8315S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8315S1O0
namespace FifthStrict.CloudRoute.Crop.P625L8316S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8316S5O0
namespace FifthStrict.CloudRoute.Crop.P625L8316S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8316S6O0
namespace FifthStrict.CloudRoute.Crop.P625L8316S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8316S15O0
namespace FifthStrict.CloudRoute.Crop.P625L8316S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8316S16O0
namespace FifthStrict.CloudRoute.Crop.P625L8317S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8317S1O0
namespace FifthStrict.CloudRoute.Crop.P625L8317S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8317S2O0
namespace FifthStrict.CloudRoute.Crop.P625L8317S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8317S3O0
namespace FifthStrict.CloudRoute.Crop.P625L8317S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8317S4O0
namespace FifthStrict.CloudRoute.Crop.P625L8327S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0051 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0051 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8327S0O0
