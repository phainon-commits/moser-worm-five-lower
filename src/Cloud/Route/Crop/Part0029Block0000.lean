import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P29L132S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(11301783264886259,11839963420357033),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,10,1,7,4,0,1,1,0] [0],.corner [1,72057594037927936,8,2,3,10,1,11,7,4,0,2,1,5,1,1,10,1,0,0] [0]],[0,1,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P29L132S0O0
namespace FifthStrict.CloudRoute.Crop.P29L132S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(10763603109415485,11301783264886259),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,10,1,7,4,0,1,1,0] [0],.corner [1,72057594037927936,8,2,3,10,1,11,7,4,0,2,1,5,1,1,10,1,0,0] [0]],[0,1,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P29L132S1O0
namespace FifthStrict.CloudRoute.Crop.P29L132S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,7,0] [0],.land 29 132 2 0],[0,0,1,-9,-3826712926832353,-5,833793552707612]⟩
def localLedger : Ledger := fun key => if key = (29,132,2,0) then some [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(833793552707612,4305441243766194),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(0,5439393586742556),(-3826712926832353,0)] else (none)
end FifthStrict.CloudRoute.Crop.P29L132S2O0
namespace FifthStrict.CloudRoute.Crop.P29L132S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(10763603109415485,12916323731298582),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,6,7,4,1,2,0] [0],.corner [1,72057594037927936,9,0,2,3,10,1,11,6,7,4,2,1,6,1,1,3,1,2,2,5,1,1,1,1,0,0,0] [0],.corner [1,72057594037927936,7,0,2,10,1,6,7,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-3,7074237752028440,2,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P29L132S4O0
namespace FifthStrict.CloudRoute.Crop.P29L162S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(82238013867330617,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(13454503886769356,13992684042240130),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,6,7,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,10,11,7,0] [0]],[0,1,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P29L162S0O0
namespace FifthStrict.CloudRoute.Crop.P29L162S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(82238013867330617,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,13454503886769356),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,7,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,10,11,4,0] [0]],[0,1,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P29L162S1O0
namespace FifthStrict.CloudRoute.Crop.P29L334S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,10,1,4,0] [0],.land 29 334 1 0],[0,1,-7,2973226754250115]⟩
def localLedger : Ledger := fun key => if key = (29,334,1,0) then some [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(2973226754250115,8610882487532388),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P29L334S1O0
namespace FifthStrict.CloudRoute.Crop.P29L334S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,10,1,4,0] [0],.land 29 334 6 0],[0,1,-7,3081188485669321]⟩
def localLedger : Ledger := fun key => if key = (29,334,6,0) then some [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(3081188485669321,8610882487532388),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P29L334S6O0
namespace FifthStrict.CloudRoute.Crop.P29L334S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,10,1,4,0] [0],.land 29 334 7 0],[0,1,-7,990735713098159]⟩
def localLedger : Ledger := fun key => if key = (29,334,7,0) then some [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(990735713098159,8610882487532388),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P29L334S7O0
namespace FifthStrict.CloudRoute.Crop.P29L334S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,5,10,1,4,2,0,4,1,1,2,1,0,0] [0],.land 29 334 8 0],[0,1,-7,3118680772423195]⟩
def localLedger : Ledger := fun key => if key = (29,334,8,0) then some [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(3118680772423195,8610882487532388),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P29L334S8O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0029Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P29L132S0O0.localLedger,P29L132S0O0.packet,P29L132S0O0.box),(P29L132S1O0.localLedger,P29L132S1O0.packet,P29L132S1O0.box),(P29L132S2O0.localLedger,P29L132S2O0.packet,P29L132S2O0.box),(P29L132S4O0.localLedger,P29L132S4O0.packet,P29L132S4O0.box),(P29L162S0O0.localLedger,P29L162S0O0.packet,P29L162S0O0.box),(P29L162S1O0.localLedger,P29L162S1O0.packet,P29L162S1O0.box),(P29L334S1O0.localLedger,P29L334S1O0.packet,P29L334S1O0.box),(P29L334S6O0.localLedger,P29L334S6O0.packet,P29L334S6O0.box),(P29L334S7O0.localLedger,P29L334S7O0.packet,P29L334S7O0.box),(P29L334S8O0.localLedger,P29L334S8O0.packet,P29L334S8O0.box)]
private theorem batchOK_Part0029Block0000 : CropRoute.batchPackets batchRows_Part0029Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P29L132S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0029Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0029Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P29L132S0O0
namespace FifthStrict.CloudRoute.Crop.P29L132S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0029Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0029Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P29L132S1O0
namespace FifthStrict.CloudRoute.Crop.P29L132S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0029Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0029Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P29L132S2O0
namespace FifthStrict.CloudRoute.Crop.P29L132S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0029Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0029Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P29L132S4O0
namespace FifthStrict.CloudRoute.Crop.P29L162S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0029Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0029Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P29L162S0O0
namespace FifthStrict.CloudRoute.Crop.P29L162S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0029Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0029Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P29L162S1O0
namespace FifthStrict.CloudRoute.Crop.P29L334S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0029Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0029Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P29L334S1O0
namespace FifthStrict.CloudRoute.Crop.P29L334S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0029Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0029Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P29L334S6O0
namespace FifthStrict.CloudRoute.Crop.P29L334S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0029Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0029Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P29L334S7O0
namespace FifthStrict.CloudRoute.Crop.P29L334S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0029Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0029Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P29L334S8O0
