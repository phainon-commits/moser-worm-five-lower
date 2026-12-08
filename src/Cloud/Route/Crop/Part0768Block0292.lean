import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L36031S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,10,1,3,4,1,3,0] [0],.land 768 36031 16 0],[0,1,-9,-4134273473160680]⟩
def localLedger : Ledger := fun key => if key = (768,36031,16,0) then some [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-4134273473160680,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36031S16O0
namespace FifthStrict.CloudRoute.Crop.P768L36044S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-6458161865649292,-5919981710178518),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 36044 3 0,.corner [1,72057594037927936,7,0,6,2,1,11,5,12,0] [0]],[0,1,-9,-86978560035361]⟩
def localLedger : Ledger := fun key => if key = (768,36044,3,0) then some [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-6458161865649292,-5919981710178518),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,-86978560035361)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36044S3O0
namespace FifthStrict.CloudRoute.Crop.P768L36062S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-9858900875970885,-9518938776799475),(-6996342021120067,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,6,2,1,5,12,0,2,1,4,1,1,2,1,0,0] [0],.land 768 36062 1 0],[0,1,-5,-6272692824355069]⟩
def localLedger : Ledger := fun key => if key = (768,36062,1,0) then some [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6272692824355069,-5381801554707744),(-9858900875970885,-9518938776799475),(-6996342021120067,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36062S1O0
namespace FifthStrict.CloudRoute.Crop.P768L36073S51O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,1,11,5,12,1,4,0] [0],.land 768 36073 51 0],[0,1,-5,-6344869313423160]⟩
def localLedger : Ledger := fun key => if key = (768,36073,51,0) then some [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-6344869313423160,-5381801554707744),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36073S51O0
namespace FifthStrict.CloudRoute.Crop.P768L36073S67O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,1,11,5,0] [0],.land 768 36073 67 0],[0,1,-5,-6192110096366514]⟩
def localLedger : Ledger := fun key => if key = (768,36073,67,0) then some [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-6192110096366514,-5381801554707744),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36073S67O0
namespace FifthStrict.CloudRoute.Crop.P768L36101S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,1,8,12,0] [0],.land 768 36101 1 0],[0,1,-5,-8495127006742040]⟩
def localLedger : Ledger := fun key => if key = (768,36101,1,0) then some [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8495127006742040,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36101S1O0
namespace FifthStrict.CloudRoute.Crop.P768L36101S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,6,2,1,8,5,12,0,0] [0],.land 768 36101 2 0],[0,1,-5,-8437804470108928]⟩
def localLedger : Ledger := fun key => if key = (768,36101,2,0) then some [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8437804470108928,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36101S2O0
namespace FifthStrict.CloudRoute.Crop.P768L36101S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,6,2,1,11,5,12,0,1,1,0] [0],.land 768 36101 3 0],[0,1,-5,-8470144638889091]⟩
def localLedger : Ledger := fun key => if key = (768,36101,3,0) then some [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8470144638889091,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36101S3O0
namespace FifthStrict.CloudRoute.Crop.P768L36101S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,1,8,12,0] [0],.land 768 36101 5 0],[0,1,-5,-8569140243882158]⟩
def localLedger : Ledger := fun key => if key = (768,36101,5,0) then some [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8569140243882158,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36101S5O0
namespace FifthStrict.CloudRoute.Crop.P768L36107S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,6,2,1,5,12,0,1,3,0] [0],.land 768 36107 5 0],[0,1,-5,-8564765627348115]⟩
def localLedger : Ledger := fun key => if key = (768,36107,5,0) then some [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8564765627348115,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36107S5O0
namespace FifthStrict.CloudRoute.Crop.P768L36110S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-7479166181771017,-6799241983428197),(-8610882487532389,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,1,8,12,0] [0],.land 768 36110 2 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0]],[0,1,2,-9,-171920051887271,-5,-8216902548098435]⟩
def localLedger : Ledger := fun key => if key = (768,36110,2,0) then some [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-7479166181771017,-6799241983428197),(-8216902548098435,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,-171920051887271)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36110S2O0
namespace FifthStrict.CloudRoute.Crop.P768L36110S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8610882487532389,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,1,11,5,12,0] [0],.land 768 36110 7 0],[0,1,-5,-8486939102331511]⟩
def localLedger : Ledger := fun key => if key = (768,36110,7,0) then some [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8486939102331511,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36110S7O0
namespace FifthStrict.CloudRoute.Crop.P768L36110S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8610882487532389,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,1,11,5,12,1,1,0] [0],.land 768 36110 10 0],[0,1,-5,-8541821048254558]⟩
def localLedger : Ledger := fun key => if key = (768,36110,10,0) then some [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8541821048254558,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36110S10O0
namespace FifthStrict.CloudRoute.Crop.P768L36119S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,72510936958291515),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-7479166181771017,-7139204082599607),(-8610882487532389,-7534522176590841),(-9178976677628066,-8839014578456656),(-8610882487532389,-8341792409797002),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,6,2,1,11,8,5,12,2,1,6,1,1,6,1,2,1,4,1,1,2,1,0,0,0] [0],.land 768 36119 0 0],[0,1,-5,-8097572290067865]⟩
def localLedger : Ledger := fun key => if key = (768,36119,0,0) then some [(71921417145622478,72510936958291515),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-7479166181771017,-7139204082599607),(-8097572290067865,-7534522176590841),(-9178976677628066,-8839014578456656),(-8610882487532389,-8341792409797002),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36119S0O0
namespace FifthStrict.CloudRoute.Crop.P768L36119S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8610882487532389,-7534522176590841),(-9178976677628066,-8839014578456656),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,1,11,5,12,0] [0],.land 768 36119 2 0],[0,1,-5,-8501011950447118]⟩
def localLedger : Ledger := fun key => if key = (768,36119,2,0) then some [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8501011950447118,-7534522176590841),(-9178976677628066,-8839014578456656),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36119S2O0
namespace FifthStrict.CloudRoute.Crop.P768L36119S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8610882487532389,-7534522176590841),(-9178976677628066,-8839014578456656),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,1,11,5,12,1,1,0] [0],.land 768 36119 5 0],[0,1,-5,-8559013269616067]⟩
def localLedger : Ledger := fun key => if key = (768,36119,5,0) then some [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8559013269616067,-7534522176590841),(-9178976677628066,-8839014578456656),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P768L36119S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0292 : List (Ledger × CropRoute.Packet × Box) := [(P768L36031S16O0.localLedger,P768L36031S16O0.packet,P768L36031S16O0.box),(P768L36044S3O0.localLedger,P768L36044S3O0.packet,P768L36044S3O0.box),(P768L36062S1O0.localLedger,P768L36062S1O0.packet,P768L36062S1O0.box),(P768L36073S51O0.localLedger,P768L36073S51O0.packet,P768L36073S51O0.box),(P768L36073S67O0.localLedger,P768L36073S67O0.packet,P768L36073S67O0.box),(P768L36101S1O0.localLedger,P768L36101S1O0.packet,P768L36101S1O0.box),(P768L36101S2O0.localLedger,P768L36101S2O0.packet,P768L36101S2O0.box),(P768L36101S3O0.localLedger,P768L36101S3O0.packet,P768L36101S3O0.box),(P768L36101S5O0.localLedger,P768L36101S5O0.packet,P768L36101S5O0.box),(P768L36107S5O0.localLedger,P768L36107S5O0.packet,P768L36107S5O0.box),(P768L36110S2O0.localLedger,P768L36110S2O0.packet,P768L36110S2O0.box),(P768L36110S7O0.localLedger,P768L36110S7O0.packet,P768L36110S7O0.box),(P768L36110S10O0.localLedger,P768L36110S10O0.packet,P768L36110S10O0.box),(P768L36119S0O0.localLedger,P768L36119S0O0.packet,P768L36119S0O0.box),(P768L36119S2O0.localLedger,P768L36119S2O0.packet,P768L36119S2O0.box),(P768L36119S5O0.localLedger,P768L36119S5O0.packet,P768L36119S5O0.box)]
private theorem batchOK_Part0768Block0292 : CropRoute.batchPackets batchRows_Part0768Block0292 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L36031S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36031S16O0
namespace FifthStrict.CloudRoute.Crop.P768L36044S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36044S3O0
namespace FifthStrict.CloudRoute.Crop.P768L36062S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36062S1O0
namespace FifthStrict.CloudRoute.Crop.P768L36073S51O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36073S51O0
namespace FifthStrict.CloudRoute.Crop.P768L36073S67O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36073S67O0
namespace FifthStrict.CloudRoute.Crop.P768L36101S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36101S1O0
namespace FifthStrict.CloudRoute.Crop.P768L36101S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36101S2O0
namespace FifthStrict.CloudRoute.Crop.P768L36101S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36101S3O0
namespace FifthStrict.CloudRoute.Crop.P768L36101S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36101S5O0
namespace FifthStrict.CloudRoute.Crop.P768L36107S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36107S5O0
namespace FifthStrict.CloudRoute.Crop.P768L36110S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36110S2O0
namespace FifthStrict.CloudRoute.Crop.P768L36110S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36110S7O0
namespace FifthStrict.CloudRoute.Crop.P768L36110S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36110S10O0
namespace FifthStrict.CloudRoute.Crop.P768L36119S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36119S0O0
namespace FifthStrict.CloudRoute.Crop.P768L36119S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36119S2O0
namespace FifthStrict.CloudRoute.Crop.P768L36119S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0292 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0292 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L36119S5O0
