import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P334L1814S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(7479166181771014,8159090380113834),(0,2152720621883097),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,3,1,11,6,12,1,3,0] [0],.land 334 1814 14 0],[0,1,-5,100184555294692]⟩
def localLedger : Ledger := fun key => if key = (334,1814,14,0) then some [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(7479166181771014,8159090380113834),(100184555294692,2152720621883097),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P334L1814S14O0
namespace FifthStrict.CloudRoute.Crop.P334L1815S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17096074567402063),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(2152720621883097,3229080932824645),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 334 1815 1 0,.corner [1,72057594037927936,8,0,9,2,3,1,11,6,7,1,3,0] [0]],[0,1,-7,8570556896180943]⟩
def localLedger : Ledger := fun key => if key = (334,1815,1,0) then some [(16506554754733027,17096074567402063),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(2152720621883097,3229080932824645),(-1359848396685640,-679924198342820),(6458161865649291,8570556896180943),(-1359848396685640,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P334L1815S1O0
namespace FifthStrict.CloudRoute.Crop.P334L1817S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(160938908858647015,162707468296654125),(0,3537118876014220),(6799241983428195,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,30517935696589824,6,0,2,3,1,6,12,0,34207290942136064,4,0,8,1,4,0,7332367399202048,5,0,2,1,6,12,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P334L1817S2O0
namespace FifthStrict.CloudRoute.Crop.P334L1817S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(160938908858647015,162707468296654125),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 334 1817 3 0,.corner [1,72057594037927936,7,0,2,3,1,11,6,12,0] [0]],[0,1,-7,8229741770204113]⟩
def localLedger : Ledger := fun key => if key = (334,1817,3,0) then some [(14148475504056880,18864634005409174),(160938908858647015,162707468296654125),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8229741770204113),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P334L1817S3O0
namespace FifthStrict.CloudRoute.Crop.P334L1817S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(160938908858647015,162707468296654125),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,3,1,6,12,1,1,0] [0],.corner [1,72057594037927936,8,0,9,8,3,1,11,4,12,1,1,0] [0],.land 334 1817 5 0],[0,1,2,-7,6609439578572517,-5,2365904454996187]⟩
def localLedger : Ledger := fun key => if key = (334,1817,5,0) then some [(14148475504056880,18864634005409174),(160938908858647015,162707468296654125),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(2365904454996187,4305441243766194),(-1359848396685640,-679924198342820),(6609439578572517,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P334L1817S5O0
namespace FifthStrict.CloudRoute.Crop.P334L1817S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(160938908858647015,162707468296654125),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,32578263818838528,4,0,8,1,4,0,4859964469906176,7,9,2,3,1,11,6,12,0,34619365749183232,7,0,2,3,1,11,6,12,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P334L1817S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0334Block0006 : List (Ledger × CropRoute.Packet × Box) := [(P334L1814S14O0.localLedger,P334L1814S14O0.packet,P334L1814S14O0.box),(P334L1815S1O0.localLedger,P334L1815S1O0.packet,P334L1815S1O0.box),(P334L1817S2O0.localLedger,P334L1817S2O0.packet,P334L1817S2O0.box),(P334L1817S3O0.localLedger,P334L1817S3O0.packet,P334L1817S3O0.box),(P334L1817S5O0.localLedger,P334L1817S5O0.packet,P334L1817S5O0.box),(P334L1817S6O0.localLedger,P334L1817S6O0.packet,P334L1817S6O0.box)]
private theorem batchOK_Part0334Block0006 : CropRoute.batchPackets batchRows_Part0334Block0006 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P334L1814S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0006 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0006 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L1814S14O0
namespace FifthStrict.CloudRoute.Crop.P334L1815S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0006 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0006 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L1815S1O0
namespace FifthStrict.CloudRoute.Crop.P334L1817S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0006 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0006 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L1817S2O0
namespace FifthStrict.CloudRoute.Crop.P334L1817S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0006 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0006 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L1817S3O0
namespace FifthStrict.CloudRoute.Crop.P334L1817S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0006 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0006 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L1817S5O0
namespace FifthStrict.CloudRoute.Crop.P334L1817S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0334Block0006 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0334Block0006 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P334L1817S6O0
