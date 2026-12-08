import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P302L1378S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(0,1359848396685639),(11839963420357033,12109053498092420),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,1,6,4,0] [0],.land 302 1378 0 0],[0,1,-4,-2593703009332051]⟩
def localLedger : Ledger := fun key => if key = (302,1378,0,0) then some [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2593703009332051,-1359848396685640),(11839963420357033,12378143575827807),(0,1359848396685639),(11839963420357033,12109053498092420),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1378S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1423S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(121809531292739705,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10898148148283178,11032693187150872),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,10,1,6,4,12,1,1,0] [0],.corner [1,72057594037927936,8,0,9,8,10,1,6,4,12,1,5,0] [0],.corner [1,72057594037927936,7,0,9,10,1,6,4,12,1,4,0] [0],.corner [1,72057594037927936,5,0,10,1,6,4,0] [0]],[0,0,1,2,-7,11301783264886259,1,2,-7,11301783264886259,-4,-594933673549968,1,2,-7,11301783264886259,1,2,-7,11301783264886259,-4,-594933673549968,-1,294759906334518,1,2,-7,11301783264886259,1,3,-7,11301783264886259,-4,-424952623964263,1,2,-7,11301783264886259,1,2,-7,11301783264886259,-4,-424952623964263,-1,294759906334518,-4,-509943148757115,-3,6189958033024885,0,3,1,2,-7,11301783264886259,-4,-594933673549968,1,2,-7,11301783264886259,1,2,-7,11301783264886259,-4,-424952623964263,-4,-509943148757115,3,3,-4,-594933673549968,1,2,-7,11301783264886259,1,2,-7,11301783264886259,-4,-424952623964263,-4,-509943148757115,-1,884279719003554,-3,6189958033024885,-1,589519812669036,0,1,3,-7,11301783264886259,1,3,-7,11301783264886259,-4,-254971574378558,1,3,-7,11301783264886259,1,3,-7,11301783264886259,-4,-254971574378558,-1,294759906334518,1,3,-7,11301783264886259,1,3,-7,11301783264886259,-4,-84990524792853,1,3,-7,11301783264886259,1,3,-7,11301783264886259,-4,-84990524792853,-1,294759906334518,-4,-169981049585705,-3,6189958033024885,0,1,2,-7,11301783264886259,1,3,-7,11301783264886259,-4,-254971574378558,1,3,-7,11301783264886259,1,3,-7,11301783264886259,-4,-84990524792853,-4,-169981049585705,1,2,-7,11301783264886259,1,3,-7,11301783264886259,-4,-254971574378558,1,3,-7,11301783264886259,1,3,-7,11301783264886259,-4,-84990524792853,-4,-169981049585705,-1,884279719003554,-3,6189958033024885,-1,589519812669036,-4,-339962099171410,0,3,1,2,-7,11301783264886259,1,2,-7,11301783264886259,-4,-424952623964263,-4,-509943148757115,3,3,1,2,-7,11301783264886259,-4,-424952623964263,-4,-509943148757115,-1,1473799531672591,-3,6189958033024885,0,1,2,-7,11301783264886259,1,2,-7,11301783264886259,-4,-254971574378558,1,3,-7,11301783264886259,1,3,-7,11301783264886259,-4,-84990524792853,-4,-169981049585705,1,2,-7,11301783264886259,1,2,-7,11301783264886259,-4,-254971574378558,1,2,-7,11301783264886259,1,3,-7,11301783264886259,-4,-84990524792853,-4,-169981049585705,-1,1473799531672591,-3,6189958033024885,-4,-339962099171410,3,0,1,2,-7,11301783264886259,1,2,-7,11301783264886259,-4,-254971574378558,1,2,-7,11301783264886259,1,2,-7,11301783264886259,-4,-84990524792853,-4,-169981049585705,3,1,2,-7,11301783264886259,-4,-254971574378558,1,2,-7,11301783264886259,1,2,-7,11301783264886259,-4,-84990524792853,-4,-169981049585705,-1,2063319344341627,-3,6189958033024885,-4,-339962099171410,-1,1768559438007109,-1,1179039625338073,-3,5305678314021330]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P302L1423S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1423S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(121809531292739705,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,10898148148283178),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,10,1,6,4,12,1,1,0] [0],.corner [1,72057594037927936,8,0,9,8,10,1,6,4,12,1,5,0] [0],.corner [1,72057594037927936,5,0,10,1,6,4,0] [0],.corner [1,72057594037927936,7,0,9,10,1,6,4,12,1,4,0] [0],.corner [1,72057594037927936,7,0,8,10,1,6,4,12,1,3,0] [0],.land 302 1423 1 0],[0,0,1,2,-7,11301783264886259,1,2,-7,11301783264886259,-1,294759906334518,1,3,-7,11301783264886259,1,3,-7,11301783264886259,-1,884279719003554,-1,589519812669036,-3,6189958033024885,0,1,3,-7,11301783264886259,2,-1,1473799531672591,2,-1,1768559438007109,-3,6189958033024885,-1,1179039625338073,-3,5305678314021330,4,0,0,5,-9,2812770344998338,-8,-1319393281808911,0,-7,11798889150603535,-7,11089157878126963,0,-6,3553536102651105,-4,-659902725623404]⟩
def localLedger : Ledger := fun key => if key = (302,1423,1,0) then some [(0,2358079250676146),(121809531292739705,122030601222490594),(3537118876014220,7074237752028440),(-659902725623404,0),(10763603109415485,10898148148283178),(2719696793371278,3553536102651105),(11089157878126963,11798889150603535),(-1319393281808911,0),(2812770344998338,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1423S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1423S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(121588461362988816,121809531292739705),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,10898148148283178),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,10,1,6,4,12,1,1,0] [0],.corner [1,72057594037927936,8,0,9,8,10,1,11,6,4,1,7,0] [0],.corner [1,72057594037927936,5,0,10,1,6,4,0] [0],.corner [1,72057594037927936,7,0,9,10,1,6,4,12,1,4,0] [10,0,0],.corner [1,72057594037927936,7,0,9,10,1,6,4,12,1,4,0] [0],.corner [1,72057594037927936,6,0,9,10,1,6,4,1,4,0] [0],.corner [1,72057594037927936,7,0,8,10,1,6,4,12,1,3,0] [0],.land 302 1423 2 0,.corner [1,72057594037927936,7,0,9,8,10,1,6,4,1,5,0] [0],.corner [1,72057594037927936,8,0,9,8,10,1,6,4,12,1,5,0] [0]],[0,0,0,1,2,-7,11301783264886259,-8,-679924198342820,3,1,2,-7,11301783264886259,-8,-679924198342820,-1,294759906334518,0,1,2,-7,11301783264886259,-8,-679924198342820,0,1,2,-7,11301783264886259,-8,-679924198342820,-1,294759906334518,-4,-558562141340362,4,1,2,-7,11301783264886259,-8,-679924198342820,0,1,2,-7,11301783264886259,-8,-679924198342820,-4,-558562141340362,4,1,5,-7,11301783264886259,-8,-679924198342820,4,1,2,-7,11301783264886259,-8,-679924198342820,-4,-558562141340362,-1,884279719003554,-1,589519812669036,-3,6189958033024885,0,4,1,5,-7,11301783264886259,-8,-679924198342820,4,1,2,-7,11301783264886259,-8,-679924198342820,-4,-558562141340362,4,1,5,-7,11301783264886259,-8,-679924198342820,4,1,5,-7,11301783264886259,-8,-679924198342820,-4,-558562141340362,-1,1473799531672591,4,1,5,-7,11301783264886259,-8,-679924198342820,4,1,5,-7,11301783264886259,-8,-679924198342820,-4,-558562141340362,2,4,1,5,-7,11301783264886259,-8,-679924198342820,-4,-558562141340362,-1,2063319344341627,-1,1768559438007109,-3,6189958033024885,-1,1179039625338073,-3,5305678314021330,6,0,0,7,-9,2919181396993848,-8,-999232024011172,0,-7,11757706794458978,-7,11244271937356768,0,0,0,4,8,5,-7,11301783264886259,9,4,-7,11301783264886259,-4,-109300021084476,-8,-679924198342820,0,-1,294759906334518,-4,-218600042168952,0,-1,589519812669036,-3,6189958033024885,0,-1,1179039625338073,-3,5305678314021330,-6,3320463653007606,-4,-437200084337903]⟩
def localLedger : Ledger := fun key => if key = (302,1423,2,0) then some [(0,2358079250676146),(121588461362988816,121809531292739705),(3537118876014220,7074237752028440),(-437200084337903,0),(10763603109415485,10898148148283178),(2719696793371278,3320463653007606),(11244271937356768,11757706794458978),(-999232024011172,0),(2919181396993848,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1423S2O0
namespace FifthStrict.CloudRoute.Crop.P302L1453S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(121588461362988816,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 302 1453 0 0,.corner [1,72057594037927936,6,0,10,1,6,4,12,1,3,0] [0]],[0,1,-7,12891531595493894]⟩
def localLedger : Ledger := fun key => if key = (302,1453,0,0) then some [(0,2358079250676146),(121588461362988816,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11301783264886259),(2719696793371278,4079545190056917),(11839963420357033,12891531595493894),(-1359848396685640,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1453S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1453S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 302 1453 1 0,.corner [1,72057594037927936,6,6,4,7,0,5,1,0] [0]],[0,1,-5,11564771145270545]⟩
def localLedger : Ledger := fun key => if key = (302,1453,1,0) then some [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11564771145270545),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1453S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0302Block0008 : List (Ledger × CropRoute.Packet × Box) := [(P302L1378S0O0.localLedger,P302L1378S0O0.packet,P302L1378S0O0.box),(P302L1423S0O0.localLedger,P302L1423S0O0.packet,P302L1423S0O0.box),(P302L1423S1O0.localLedger,P302L1423S1O0.packet,P302L1423S1O0.box),(P302L1423S2O0.localLedger,P302L1423S2O0.packet,P302L1423S2O0.box),(P302L1453S0O0.localLedger,P302L1453S0O0.packet,P302L1453S0O0.box),(P302L1453S1O0.localLedger,P302L1453S1O0.packet,P302L1453S1O0.box)]
private theorem batchOK_Part0302Block0008 : CropRoute.batchPackets batchRows_Part0302Block0008 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P302L1378S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0008 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0008 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1378S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1423S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0008 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0008 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1423S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1423S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0008 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0008 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1423S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1423S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0008 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0008 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1423S2O0
namespace FifthStrict.CloudRoute.Crop.P302L1453S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0008 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0008 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1453S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1453S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0008 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0008 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1453S1O0
