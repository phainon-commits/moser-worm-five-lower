import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P366L11004S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,1,4,0] [0],.corner [2,53359808838572544,4,0,8,1,4,0,18697785199355392,4,0,2,1,4,0] [0]],[0,1,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P366L11004S10O0
namespace FifthStrict.CloudRoute.Crop.P366L11006S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(153864671106618575,155633230544625685),(0,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,3,1,4,6,7,12,2,1,5,1,1,3,1,0,0] [0],.land 366 11006 0 0,.corner [1,72057594037927936,7,0,8,3,1,4,12,9,2,1,4,1,1,3,1,0,0] [0]],[0,1,2,-9,7474860650455257,-6,2536166461644646]⟩
def localLedger : Ledger := fun key => if key = (366,11006,0,0) then some [(0,4716158501352293),(153864671106618575,155633230544625685),(0,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(2536166461644646,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,7474860650455257)] else (none)
end FifthStrict.CloudRoute.Crop.P366L11006S0O0
namespace FifthStrict.CloudRoute.Crop.P366L11006S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(153864671106618575,155633230544625685),(0,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,3,1,4,6,7,12,2,1,5,1,1,3,1,0,0] [0],.land 366 11006 1 0,.corner [1,72057594037927936,8,0,8,3,1,11,4,12,9,2,0,4,1,1,8,1,0,0] [0]],[0,1,2,-9,8030529183999036,-6,842673210020905]⟩
def localLedger : Ledger := fun key => if key = (366,11006,1,0) then some [(0,4716158501352293),(153864671106618575,155633230544625685),(0,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(842673210020905,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8030529183999036)] else (none)
end FifthStrict.CloudRoute.Crop.P366L11006S1O0
namespace FifthStrict.CloudRoute.Crop.P366L11006S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.land 366 11006 6 0,.corner [1,72057594037927936,8,0,8,1,5,11,6,4,12,2,3,7,1,1,11,1,0,0] [0]],[0,1,-9,14700195940820335]⟩
def localLedger : Ledger := fun key => if key = (366,11006,6,0) then some [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(8610882487532388,14700195940820335)] else (none)
end FifthStrict.CloudRoute.Crop.P366L11006S6O0
namespace FifthStrict.CloudRoute.Crop.P366L11008S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.land 366 11008 4 0,.corner [1,72057594037927936,9,0,8,1,5,11,6,4,12,9,2,2,7,1,1,5,1,2,1,5,1,1,11,1,0,0,0] [0]],[0,1,-9,15126057762736369]⟩
def localLedger : Ledger := fun key => if key = (366,11008,4,0) then some [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,15126057762736369)] else (none)
end FifthStrict.CloudRoute.Crop.P366L11008S4O0
namespace FifthStrict.CloudRoute.Crop.P366L11008S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,1,3,4,0] [0],.land 366 11008 5 0],[0,1,-9,818407094652693]⟩
def localLedger : Ledger := fun key => if key = (366,11008,5,0) then some [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(818407094652693,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P366L11008S5O0
namespace FifthStrict.CloudRoute.Crop.P366L11008S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [2,50972784563137792,6,8,1,6,4,7,0,2,1,4,1,1,6,1,0,0,21084809474790144,6,8,3,6,4,7,0,2,1,5,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,0,9,1,3,4,0] [0],.land 366 11008 6 0,.corner [1,72057594037927936,8,0,9,8,1,3,5,6,4,2,2,6,1,1,1,1,0,0] [0]],[0,1,2,-9,3436294794271693,3,-6,18454511882346841,-4,14209645855008630]⟩
def localLedger : Ledger := fun key => if key = (366,11008,6,0) then some [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(14209645855008630,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,18454511882346841),(10763603109415485,12916323731298582),(-10878787173485114,0),(3436294794271693,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P366L11008S6O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 366 11010 1 0,.corner [1,72057594037927936,7,9,0,8,1,6,4,12,2,0,3,1,1,0,1,0,0] [0]],[0,1,-9,8207032098867120]⟩
def localLedger : Ledger := fun key => if key = (366,11010,1,0) then some [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(10763603109415485,11839963420357033),(0,10878787173485113),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,8207032098867120)] else (none)
end FifthStrict.CloudRoute.Crop.P366L11010S1O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,1,4,0] [0],.corner [2,53359808838572544,4,0,8,1,4,0,18697785199355392,4,0,2,1,4,0] [0]],[0,1,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P366L11010S2O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,1,4,0] [0],.corner [2,53359808838572544,4,0,8,1,4,0,18697785199355392,4,0,2,1,4,0] [0]],[0,1,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P366L11010S4O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,1,4,0] [0],.corner [1,72057594037927936,7,9,8,1,3,6,4,12,2,2,6,1,1,3,1,0,0] [9,0,0]],[0,1,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P366L11010S5O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,1,4,0] [0],.corner [2,53359808838572544,4,0,8,1,4,0,18697785199355392,4,0,2,1,4,0] [0]],[0,1,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P366L11010S6O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,1,4,0] [0],.corner [1,72057594037927936,8,0,8,1,3,6,4,12,9,2,2,6,1,1,3,1,0,0] [10,9,0,12,0,0,0]],[0,1,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P366L11010S7O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,9,1,4,0] [0],.corner [1,72057594037927936,5,0,9,8,1,4,0] [10,0,6,0,0]],[0,1,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P366L11010S8O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,1,4,0] [0],.corner [1,72057594037927936,5,9,1,11,4,12,0] [0]],[0,1,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P366L11010S9O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,1,4,0] [0],.corner [1,72057594037927936,5,9,1,11,4,12,0] [0]],[0,1,-1,9432317002704587]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P366L11010S10O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0366Block0013 : List (Ledger × CropRoute.Packet × Box) := [(P366L11004S10O0.localLedger,P366L11004S10O0.packet,P366L11004S10O0.box),(P366L11006S0O0.localLedger,P366L11006S0O0.packet,P366L11006S0O0.box),(P366L11006S1O0.localLedger,P366L11006S1O0.packet,P366L11006S1O0.box),(P366L11006S6O0.localLedger,P366L11006S6O0.packet,P366L11006S6O0.box),(P366L11008S4O0.localLedger,P366L11008S4O0.packet,P366L11008S4O0.box),(P366L11008S5O0.localLedger,P366L11008S5O0.packet,P366L11008S5O0.box),(P366L11008S6O0.localLedger,P366L11008S6O0.packet,P366L11008S6O0.box),(P366L11010S1O0.localLedger,P366L11010S1O0.packet,P366L11010S1O0.box),(P366L11010S2O0.localLedger,P366L11010S2O0.packet,P366L11010S2O0.box),(P366L11010S4O0.localLedger,P366L11010S4O0.packet,P366L11010S4O0.box),(P366L11010S5O0.localLedger,P366L11010S5O0.packet,P366L11010S5O0.box),(P366L11010S6O0.localLedger,P366L11010S6O0.packet,P366L11010S6O0.box),(P366L11010S7O0.localLedger,P366L11010S7O0.packet,P366L11010S7O0.box),(P366L11010S8O0.localLedger,P366L11010S8O0.packet,P366L11010S8O0.box),(P366L11010S9O0.localLedger,P366L11010S9O0.packet,P366L11010S9O0.box),(P366L11010S10O0.localLedger,P366L11010S10O0.packet,P366L11010S10O0.box)]
private theorem batchOK_Part0366Block0013 : CropRoute.batchPackets batchRows_Part0366Block0013 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P366L11004S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11004S10O0
namespace FifthStrict.CloudRoute.Crop.P366L11006S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11006S0O0
namespace FifthStrict.CloudRoute.Crop.P366L11006S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11006S1O0
namespace FifthStrict.CloudRoute.Crop.P366L11006S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11006S6O0
namespace FifthStrict.CloudRoute.Crop.P366L11008S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11008S4O0
namespace FifthStrict.CloudRoute.Crop.P366L11008S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11008S5O0
namespace FifthStrict.CloudRoute.Crop.P366L11008S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11008S6O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11010S1O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11010S2O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11010S4O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11010S5O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11010S6O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11010S7O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11010S8O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11010S9O0
namespace FifthStrict.CloudRoute.Crop.P366L11010S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0013 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0013 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L11010S10O0
