import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P31L77S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(11301783264886259,11839963420357033),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,1,11,7,4,2,0,3,1,1,2,1,0,0] [0],.land 31 77 0 0,.corner [1,72057594037927936,5,0,2,5,1,4,0] [0]],[0,0,1,0,-9,2747684323183580,2,-5,7574465142117945,-5,5632989283492376,-4,-8145625337803938]⟩
def localLedger : Ledger := fun key => if key = (31,77,0,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-8145625337803938,-5439393586742557),(5632989283492376,7574465142117945),(-2719696793371279,0),(11301783264886259,11839963420357033),(0,2719696793371278),(0,2747684323183580)] else (none)
end FifthStrict.CloudRoute.Crop.P31L77S0O0
namespace FifthStrict.CloudRoute.Crop.P31L77S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(11301783264886259,11839963420357033),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,3,1,11,7,0] [0],.land 31 77 1 0,.corner [1,72057594037927936,6,0,2,5,1,11,7,1,3,0] [0]],[0,1,2,-9,3143630714358829,-5,4664368046004457]⟩
def localLedger : Ledger := fun key => if key = (31,77,1,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4664368046004457,8610882487532388),(-5439393586742557,-2719696793371279),(11301783264886259,11839963420357033),(0,2719696793371278),(0,3143630714358829)] else (none)
end FifthStrict.CloudRoute.Crop.P31L77S1O0
namespace FifthStrict.CloudRoute.Crop.P31L106S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(82238013867330617,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,13454503886769356),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,11,7,2,1,5,1,1,10,1,0,0] [2,0,9,4,12,0,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P31L106S0O0
namespace FifthStrict.CloudRoute.Crop.P31L106S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(0,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 31 106 2 0,.corner [1,72057594037927936,8,0,2,5,1,11,4,7,8,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,5,1,11,7,0] [0],.corner [1,72057594037927936,5,0,2,1,11,7,0] [2,0,12,10,0,0,0]],[0,1,-9,7705761284214453,2,3,-1,9432317002704587,-7,13307737699808846]⟩
def localLedger : Ledger := fun key => if key = (31,106,2,0) then some [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,13307737699808846),(0,5439393586742556),(4305441243766194,7705761284214453)] else (none)
end FifthStrict.CloudRoute.Crop.P31L106S2O0
namespace FifthStrict.CloudRoute.Crop.P31L106S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,5,3,1,11,7,8,2,2,6,1,1,3,1,0,0] [0],.corner [1,72057594037927936,6,0,2,1,11,7,8,1,1,0] [0]],[0,1,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P31L106S3O0
namespace FifthStrict.CloudRoute.Crop.P31L109S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(13454503886769356,13992684042240130),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 31 109 0 0,.corner [1,72057594037927936,5,0,5,10,11,4,0] [0]],[0,1,-5,11340641043047153]⟩
def localLedger : Ledger := fun key => if key = (31,109,0,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11340641043047153),(-5439393586742557,0),(13454503886769356,13992684042240130),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P31L109S0O0
namespace FifthStrict.CloudRoute.Crop.P31L109S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,13454503886769356),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 31 109 1 0,.corner [1,72057594037927936,5,0,5,10,11,4,0] [0]],[0,1,-5,11051076160253859]⟩
def localLedger : Ledger := fun key => if key = (31,109,1,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11051076160253859),(-5439393586742557,0),(12916323731298582,13454503886769356),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P31L109S1O0
namespace FifthStrict.CloudRoute.Crop.P31L109S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,15069044353181679),(0,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 31 109 2 0,.corner [1,72057594037927936,5,0,5,1,11,4,0] [0]],[0,1,-5,11413010646467265]⟩
def localLedger : Ledger := fun key => if key = (31,109,2,0) then some [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11413010646467265),(-5439393586742557,0),(12916323731298582,15069044353181679),(0,5439393586742556),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P31L109S2O0
namespace FifthStrict.CloudRoute.Crop.P31L109S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,15069044353181679),(0,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 31 109 4 0,.corner [1,72057594037927936,5,0,5,1,11,4,0] [0]],[0,1,-5,11762685974206999]⟩
def localLedger : Ledger := fun key => if key = (31,109,4,0) then some [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,11762685974206999),(-5439393586742557,0),(12916323731298582,15069044353181679),(0,5439393586742556),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P31L109S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0031Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P31L77S0O0.localLedger,P31L77S0O0.packet,P31L77S0O0.box),(P31L77S1O0.localLedger,P31L77S1O0.packet,P31L77S1O0.box),(P31L106S0O0.localLedger,P31L106S0O0.packet,P31L106S0O0.box),(P31L106S2O0.localLedger,P31L106S2O0.packet,P31L106S2O0.box),(P31L106S3O0.localLedger,P31L106S3O0.packet,P31L106S3O0.box),(P31L109S0O0.localLedger,P31L109S0O0.packet,P31L109S0O0.box),(P31L109S1O0.localLedger,P31L109S1O0.packet,P31L109S1O0.box),(P31L109S2O0.localLedger,P31L109S2O0.packet,P31L109S2O0.box),(P31L109S4O0.localLedger,P31L109S4O0.packet,P31L109S4O0.box)]
private theorem batchOK_Part0031Block0000 : CropRoute.batchPackets batchRows_Part0031Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P31L77S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0031Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0031Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P31L77S0O0
namespace FifthStrict.CloudRoute.Crop.P31L77S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0031Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0031Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P31L77S1O0
namespace FifthStrict.CloudRoute.Crop.P31L106S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0031Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0031Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P31L106S0O0
namespace FifthStrict.CloudRoute.Crop.P31L106S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0031Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0031Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P31L106S2O0
namespace FifthStrict.CloudRoute.Crop.P31L106S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0031Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0031Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P31L106S3O0
namespace FifthStrict.CloudRoute.Crop.P31L109S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0031Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0031Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P31L109S0O0
namespace FifthStrict.CloudRoute.Crop.P31L109S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0031Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0031Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P31L109S1O0
namespace FifthStrict.CloudRoute.Crop.P31L109S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0031Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0031Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P31L109S2O0
namespace FifthStrict.CloudRoute.Crop.P31L109S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0031Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0031Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P31L109S4O0
