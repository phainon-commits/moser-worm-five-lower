import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P625L5833S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(333815593923842024,334257733783343802),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-7265432098855454),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,7,10,1,3,5,0] [0],.land 625 5833 0 0],[0,1,-9,-3949250468373552]⟩
def localLedger : Ledger := fun key => if key = (625,5833,0,0) then some [(62489100142917890,63668139768255964),(333815593923842024,334257733783343802),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-7265432098855454),(1359848396685639,2719696793371278),(-3949250468373552,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5833S0O0
namespace FifthStrict.CloudRoute.Crop.P625L5833S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(333373454064340247,334257733783343802),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,3,5,0] [0],.land 625 5833 1 0],[0,1,-9,-4247349852604698]⟩
def localLedger : Ledger := fun key => if key = (625,5833,1,0) then some [(62489100142917890,63668139768255964),(333373454064340247,334257733783343802),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4247349852604698,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5833S1O0
namespace FifthStrict.CloudRoute.Crop.P625L5833S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(333373454064340247,334257733783343802),(0,3537118876014220),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5833 3 0,.corner [1,72057594037927936,6,0,2,1,3,5,12,0] [0]],[0,1,-9,-55015973047957]⟩
def localLedger : Ledger := fun key => if key = (625,5833,3,0) then some [(62489100142917890,63668139768255964),(333373454064340247,334257733783343802),(0,3537118876014220),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,-55015973047957)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5833S3O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,5,0,6,2,7,1,0] [0],.land 625 5844 5 0],[0,1,-5,-6959039966414452]⟩
def localLedger : Ledger := fun key => if key = (625,5844,5,0) then some [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(11558711371827932,12238635570170752),(-6959039966414452,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5844S5O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 625 5844 10 0,.corner [1,72057594037927936,6,0,2,10,1,5,12,0] [0]],[0,1,-7,-6647669735089339]⟩
def localLedger : Ledger := fun key => if key = (625,5844,10,0) then some [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6647669735089339),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5844S10O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 625 5844 11 0,.corner [1,72057594037927936,6,0,2,10,1,5,12,0] [0]],[0,1,-7,-6647669735089339]⟩
def localLedger : Ledger := fun key => if key = (625,5844,11,0) then some [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6647669735089339),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5844S11O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5844 14 0,.corner [1,72057594037927936,5,0,2,1,5,12,0] [0]],[0,1,-7,-6838827002856916]⟩
def localLedger : Ledger := fun key => if key = (625,5844,14,0) then some [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6838827002856916),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5844S14O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5844 15 0,.corner [1,72057594037927936,5,0,2,1,5,12,0] [0]],[0,1,-7,-6838827002856916]⟩
def localLedger : Ledger := fun key => if key = (625,5844,15,0) then some [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6838827002856916),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5844S15O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5844 18 0,.corner [1,72057594037927936,7,0,2,10,1,11,5,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,-7,-6670181248042728]⟩
def localLedger : Ledger := fun key => if key = (625,5844,18,0) then some [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6670181248042728),(1359848396685639,2719696793371278),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5844S18O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5844 19 0,.corner [1,72057594037927936,7,0,2,10,1,11,5,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,-7,-6670181248042728]⟩
def localLedger : Ledger := fun key => if key = (625,5844,19,0) then some [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6670181248042728),(1359848396685639,2719696793371278),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5844S19O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5844 24 0,.corner [1,72057594037927936,6,0,2,1,11,5,12,0] [0]],[0,1,-7,-6556356190196656]⟩
def localLedger : Ledger := fun key => if key = (625,5844,24,0) then some [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6556356190196656),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5844S24O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 5844 25 0,.corner [1,72057594037927936,6,0,2,1,11,5,12,0] [0]],[0,1,-7,-6556356190196656]⟩
def localLedger : Ledger := fun key => if key = (625,5844,25,0) then some [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6556356190196656),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5844S25O0
namespace FifthStrict.CloudRoute.Crop.P625L5862S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,39175037716317440,6,5,0,6,2,7,1,2,1,4,1,1,6,1,0,0,29006958007760384,7,6,2,7,1,3,5,0,2,2,6,1,1,1,1,0,0,3875598313850112,6,0,6,2,1,3,5,2,2,5,1,1,1,1,0,0] [0],.land 625 5862 5 0],[0,1,-5,-7264993628395732]⟩
def localLedger : Ledger := fun key => if key = (625,5862,5,0) then some [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7264993628395732,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5862S5O0
namespace FifthStrict.CloudRoute.Crop.P625L5863S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,11,1,5,0] [0],.land 625 5863 8 0],[0,1,-5,-6990243786936636]⟩
def localLedger : Ledger := fun key => if key = (625,5863,8,0) then some [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(12238635570170752,13598483966856391),(-6990243786936636,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5863S8O0
namespace FifthStrict.CloudRoute.Crop.P625L5863S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,5,1,3,0] [0],.land 625 5863 9 0],[0,1,-5,-7264993628395732]⟩
def localLedger : Ledger := fun key => if key = (625,5863,9,0) then some [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7264993628395732,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5863S9O0
namespace FifthStrict.CloudRoute.Crop.P625L5863S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,5,1,3,0] [0],.land 625 5863 10 0],[0,1,-5,-7387393539932318]⟩
def localLedger : Ledger := fun key => if key = (625,5863,10,0) then some [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7387393539932318,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L5863S10O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0625Block0040 : List (Ledger × CropRoute.Packet × Box) := [(P625L5833S0O0.localLedger,P625L5833S0O0.packet,P625L5833S0O0.box),(P625L5833S1O0.localLedger,P625L5833S1O0.packet,P625L5833S1O0.box),(P625L5833S3O0.localLedger,P625L5833S3O0.packet,P625L5833S3O0.box),(P625L5844S5O0.localLedger,P625L5844S5O0.packet,P625L5844S5O0.box),(P625L5844S10O0.localLedger,P625L5844S10O0.packet,P625L5844S10O0.box),(P625L5844S11O0.localLedger,P625L5844S11O0.packet,P625L5844S11O0.box),(P625L5844S14O0.localLedger,P625L5844S14O0.packet,P625L5844S14O0.box),(P625L5844S15O0.localLedger,P625L5844S15O0.packet,P625L5844S15O0.box),(P625L5844S18O0.localLedger,P625L5844S18O0.packet,P625L5844S18O0.box),(P625L5844S19O0.localLedger,P625L5844S19O0.packet,P625L5844S19O0.box),(P625L5844S24O0.localLedger,P625L5844S24O0.packet,P625L5844S24O0.box),(P625L5844S25O0.localLedger,P625L5844S25O0.packet,P625L5844S25O0.box),(P625L5862S5O0.localLedger,P625L5862S5O0.packet,P625L5862S5O0.box),(P625L5863S8O0.localLedger,P625L5863S8O0.packet,P625L5863S8O0.box),(P625L5863S9O0.localLedger,P625L5863S9O0.packet,P625L5863S9O0.box),(P625L5863S10O0.localLedger,P625L5863S10O0.packet,P625L5863S10O0.box)]
private theorem batchOK_Part0625Block0040 : CropRoute.batchPackets batchRows_Part0625Block0040 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P625L5833S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5833S0O0
namespace FifthStrict.CloudRoute.Crop.P625L5833S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5833S1O0
namespace FifthStrict.CloudRoute.Crop.P625L5833S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5833S3O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5844S5O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5844S10O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5844S11O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5844S14O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5844S15O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5844S18O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5844S19O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5844S24O0
namespace FifthStrict.CloudRoute.Crop.P625L5844S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5844S25O0
namespace FifthStrict.CloudRoute.Crop.P625L5862S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5862S5O0
namespace FifthStrict.CloudRoute.Crop.P625L5863S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5863S8O0
namespace FifthStrict.CloudRoute.Crop.P625L5863S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5863S9O0
namespace FifthStrict.CloudRoute.Crop.P625L5863S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0040 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0040 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L5863S10O0
