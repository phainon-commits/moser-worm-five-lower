import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P113L1244S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,1,7,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,5,1,11,7,4,2,2,6,1,1,5,1,0,0] [0]],[0,1,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P113L1244S3O0
namespace FifthStrict.CloudRoute.Crop.P113L1244S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,1,7,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,5,1,11,7,4,2,2,6,1,1,5,1,0,0] [0]],[0,1,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P113L1244S4O0
namespace FifthStrict.CloudRoute.Crop.P113L1255S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 113 1255 0 0],[0,0,1,0,-6,833920374073119,-5,-4984382306310359,-4,4282330211630409]⟩
def localLedger : Ledger := fun key => if key = (113,1255,0,0) then some [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(4282330211630409,5439393586742556),(-4984382306310359,-4305441243766195),(0,833920374073119),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1255S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1255S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 113 1255 1 0],[0,0,1,0,-6,2586724951925418,-5,-5822719090322063,-4,2849841094827090]⟩
def localLedger : Ledger := fun key => if key = (113,1255,1,0) then some [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(2849841094827090,5439393586742556),(-5822719090322063,-4305441243766195),(0,2586724951925418),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1255S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1255S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 113 1255 2 0],[0,0,1,0,-6,3759086154251817,-5,-6507247498707928,-4,1676893343685222]⟩
def localLedger : Ledger := fun key => if key = (113,1255,2,0) then some [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(1676893343685222,5439393586742556),(-6507247498707928,-4305441243766195),(0,3759086154251817),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1255S2O0
namespace FifthStrict.CloudRoute.Crop.P113L1255S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 113 1255 6 0],[0,1,-5,-8166394498133490]⟩
def localLedger : Ledger := fun key => if key = (113,1255,6,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-8166394498133490,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1255S6O0
namespace FifthStrict.CloudRoute.Crop.P113L1257S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,5,10,1,7,4,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,5,1,7,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P113L1257S3O0
namespace FifthStrict.CloudRoute.Crop.P113L1262S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10708806123899408,10878787173485113),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,7,12,0] [0],.land 113 1262 0 0],[0,1,-5,-6383755914621668]⟩
def localLedger : Ledger := fun key => if key = (113,1262,0,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10708806123899408,10878787173485113),(-6383755914621668,-4305441243766195),(0,679924198342819),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1262S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1262S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10538825074313703,10708806123899408),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,7,12,0] [0],.land 113 1262 1 0],[0,1,-5,-6285274800850032]⟩
def localLedger : Ledger := fun key => if key = (113,1262,1,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10538825074313703,10708806123899408),(-6285274800850032,-4305441243766195),(0,679924198342819),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1262S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1262S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10708806123899408,10878787173485113),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 113 1262 2 0,.corner [1,72057594037927936,8,0,8,5,10,1,3,4,12,1,7,0] [0]],[0,1,-5,-4888765481901730]⟩
def localLedger : Ledger := fun key => if key = (113,1262,2,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10708806123899408,10878787173485113),(-6458161865649292,-4888765481901730),(0,679924198342819),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1262S2O0
namespace FifthStrict.CloudRoute.Crop.P113L1270S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9858900875970883,10198862975142293),(-6458161865649292,-4305441243766195),(0,339962099171409),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,7,0] [0],.land 113 1270 0 0],[0,1,-5,-5783929046299565]⟩
def localLedger : Ledger := fun key => if key = (113,1270,0,0) then some [(60131020892241743,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9858900875970883,10198862975142293),(-5783929046299565,-4305441243766195),(0,339962099171409),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1270S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1270S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,5,10,1,11,7,12,2,2,6,1,1,10,1,0,0] [0],.land 113 1270 1 0],[0,1,-5,-5924259769536549]⟩
def localLedger : Ledger := fun key => if key = (113,1270,1,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(9518938776799473,10198862975142293),(-5924259769536549,-4305441243766195),(0,679924198342819),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1270S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1276S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(59541501079572706,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10538825074313703,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,7,12,1,3,0] [0],.land 113 1276 0 0],[0,1,-5,-5844963269601571]⟩
def localLedger : Ledger := fun key => if key = (113,1276,0,0) then some [(59541501079572706,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10538825074313703,10878787173485113),(-5844963269601571,-4305441243766195),(0,339962099171409),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1276S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1276S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,679924198342819),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,11,7,12,2,1,4,1,1,10,1,0,0] [0],.land 113 1276 1 0],[0,1,-5,-5950764714351520]⟩
def localLedger : Ledger := fun key => if key = (113,1276,1,0) then some [(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-5950764714351520,-4305441243766195),(0,679924198342819),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1276S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1276S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,679924198342819),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,11,7,12,2,1,5,1,1,10,1,0,0] [0],.land 113 1276 2 0],[0,1,-5,-5950764714351520]⟩
def localLedger : Ledger := fun key => if key = (113,1276,2,0) then some [(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-5950764714351520,-4305441243766195),(0,679924198342819),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1276S2O0
namespace FifthStrict.CloudRoute.Crop.P113L1281S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(679924198342819,1019886297514229),(-7534522176590841,-7265432098855454),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 113 1281 0 0],[0,1,-5,-5657733861285002]⟩
def localLedger : Ledger := fun key => if key = (113,1281,0,0) then some [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-5657733861285002,-4305441243766195),(679924198342819,1019886297514229),(-7534522176590841,-7265432098855454),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L1281S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0113Block0015 : List (Ledger × CropRoute.Packet × Box) := [(P113L1244S3O0.localLedger,P113L1244S3O0.packet,P113L1244S3O0.box),(P113L1244S4O0.localLedger,P113L1244S4O0.packet,P113L1244S4O0.box),(P113L1255S0O0.localLedger,P113L1255S0O0.packet,P113L1255S0O0.box),(P113L1255S1O0.localLedger,P113L1255S1O0.packet,P113L1255S1O0.box),(P113L1255S2O0.localLedger,P113L1255S2O0.packet,P113L1255S2O0.box),(P113L1255S6O0.localLedger,P113L1255S6O0.packet,P113L1255S6O0.box),(P113L1257S3O0.localLedger,P113L1257S3O0.packet,P113L1257S3O0.box),(P113L1262S0O0.localLedger,P113L1262S0O0.packet,P113L1262S0O0.box),(P113L1262S1O0.localLedger,P113L1262S1O0.packet,P113L1262S1O0.box),(P113L1262S2O0.localLedger,P113L1262S2O0.packet,P113L1262S2O0.box),(P113L1270S0O0.localLedger,P113L1270S0O0.packet,P113L1270S0O0.box),(P113L1270S1O0.localLedger,P113L1270S1O0.packet,P113L1270S1O0.box),(P113L1276S0O0.localLedger,P113L1276S0O0.packet,P113L1276S0O0.box),(P113L1276S1O0.localLedger,P113L1276S1O0.packet,P113L1276S1O0.box),(P113L1276S2O0.localLedger,P113L1276S2O0.packet,P113L1276S2O0.box),(P113L1281S0O0.localLedger,P113L1281S0O0.packet,P113L1281S0O0.box)]
private theorem batchOK_Part0113Block0015 : CropRoute.batchPackets batchRows_Part0113Block0015 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P113L1244S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1244S3O0
namespace FifthStrict.CloudRoute.Crop.P113L1244S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1244S4O0
namespace FifthStrict.CloudRoute.Crop.P113L1255S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1255S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1255S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1255S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1255S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1255S2O0
namespace FifthStrict.CloudRoute.Crop.P113L1255S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1255S6O0
namespace FifthStrict.CloudRoute.Crop.P113L1257S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1257S3O0
namespace FifthStrict.CloudRoute.Crop.P113L1262S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1262S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1262S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1262S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1262S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1262S2O0
namespace FifthStrict.CloudRoute.Crop.P113L1270S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1270S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1270S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1270S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1276S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1276S0O0
namespace FifthStrict.CloudRoute.Crop.P113L1276S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1276S1O0
namespace FifthStrict.CloudRoute.Crop.P113L1276S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1276S2O0
namespace FifthStrict.CloudRoute.Crop.P113L1281S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0015 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0015 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L1281S0O0
