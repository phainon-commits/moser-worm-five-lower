import CropRoute
import Coverage.Historical.Snapshots.stationaryView
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CropGenerated.P30L112S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(14148475504056880,17685594380071100),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 30 112 0 0],[0]⟩
def localLedger : Ledger := fun key => if key = (30,112,0,0) then some [(0,18864634005409174),(14148475504056880,17685594380071100),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
theorem route (links : ∀ k b, localLedger k = some b → stationaryView.lookup k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ stationaryView.has (nativeCoord p) := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
#print axioms route
end FifthStrict.CropGenerated.P30L112S0O0
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CropGenerated.P30L112S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 30 112 1 0],[0]⟩
def localLedger : Ledger := fun key => if key = (30,112,1,0) then some [(0,18864634005409174),(14148475504056880,28296951008113761),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
theorem route (links : ∀ k b, localLedger k = some b → stationaryView.lookup k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ stationaryView.has (nativeCoord p) := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
#print axioms route
end FifthStrict.CropGenerated.P30L112S1O0
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CropGenerated.P30L112S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 30 112 2 0,.corner [4,54359669146410240,5,0,5,1,7,8,0,1476812903565056,4,0,2,1,4,0,14276315045788416,5,0,5,6,1,4,0,1944796942164224,5,0,2,1,4,8,0] [0]],[0,1,-5,7434871568067969]⟩
def localLedger : Ledger := fun key => if key = (30,112,2,0) then some [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,7434871568067969),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
theorem route (links : ∀ k b, localLedger k = some b → stationaryView.lookup k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ stationaryView.has (nativeCoord p) := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
#print axioms route
end FifthStrict.CropGenerated.P30L112S2O0
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CropGenerated.P30L112S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 30 112 3 0,.corner [4,54359669146410240,5,0,5,1,7,8,0,1476812903565056,4,0,2,1,4,0,14276315045788416,5,0,5,6,1,4,0,1944796942164224,5,0,2,1,4,8,0] [0]],[0,1,-5,7948260308309994]⟩
def localLedger : Ledger := fun key => if key = (30,112,3,0) then some [(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,7948260308309994),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
theorem route (links : ∀ k b, localLedger k = some b → stationaryView.lookup k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ stationaryView.has (nativeCoord p) := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
#print axioms route
end FifthStrict.CropGenerated.P30L112S3O0
