import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P783L6706S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,5,0,2,3,1,11,8,2,2,5,1,1,3,1,0,0] [0],.land 783 6706 2 0],[0,1,-5,262370346803380]⟩
def localLedger : Ledger := fun key => if key = (783,6706,2,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(262370346803380,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S2O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,3,1,8,0] [0],.land 783 6706 3 0],[0,1,-5,262490682985423]⟩
def localLedger : Ledger := fun key => if key = (783,6706,3,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(262490682985423,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S3O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,6,1,8,0] [0],.corner [1,72057594037927936,7,0,2,10,1,4,8,5,2,1,4,1,1,10,1,0,0] [6,5,0,1,10,0,12,0,2,0,0,0,0],.corner [1,72057594037927936,7,0,6,10,1,4,8,5,2,1,4,1,1,10,1,0,0] [0]],[0,1,2,-5,12916323731298582,-2,431528502873734856]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L6706S5O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6706 6 0,.corner [1,72057594037927936,6,0,6,10,1,4,8,2,3,5,1,1,4,1,0,0] [0]],[0,1,-5,17078515198693317]⟩
def localLedger : Ledger := fun key => if key = (783,6706,6,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(8610882487532388,17078515198693317),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S6O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-5439393586742557,0),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,4,8,0] [6,0,0],.corner [1,72057594037927936,7,0,2,6,10,1,4,8,2,1,5,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,0,6,10,1,4,8,12,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,6,0,2,10,1,4,8,2,0,3,1,1,2,1,0,0] [0],.land 783 6706 7 0,.corner [1,72057594037927936,6,0,6,10,1,4,8,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,0,6,10,1,4,8,2,1,4,1,1,10,1,0,0] [2,6,0,0,0]],[0,1,2,3,4,-9,2155922140786202,3,-7,16868284285783901,-7,12583889624084303,-6,-14603740366017105,5,-5,12294367975847433,-5,10251277939261460,6,-4,-2073670558919728]⟩
def localLedger : Ledger := fun key => if key = (783,6706,7,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-5439393586742557,-2073670558919728),(10251277939261460,12294367975847433),(-14603740366017105,-10878787173485114),(12583889624084303,16868284285783901),(-5439393586742557,0),(2155922140786202,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S7O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,4,8,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,0,6,10,1,4,8,1,4,0] [0],.corner [1,72057594037927936,5,0,10,1,4,8,0] [0]],[0,1,-5,12916323731298582,0,2,-5,12916323731298582,-2,445676978377791737]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L6706S8O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6706 9 0,.corner [1,72057594037927936,6,0,6,10,1,4,8,2,1,4,1,1,10,1,0,0] [0]],[0,1,-5,15133234699102547]⟩
def localLedger : Ledger := fun key => if key = (783,6706,9,0) then some [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-10878787173485114,-5439393586742557),(8610882487532388,15133234699102547),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S9O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-5439393586742557,0),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,4,8,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,0,6,10,1,4,8,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,0,2,10,1,4,8,1,4,0] [0],.corner [1,72057594037927936,5,0,10,1,4,8,0] [0]],[0,1,-5,12916323731298582,2,3,-5,12916323731298582,-2,445676978377791737]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L6706S10O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6706 12 0,.corner [1,72057594037927936,6,0,2,6,1,4,12,1,3,0] [0]],[0,1,-5,7945558869109512]⟩
def localLedger : Ledger := fun key => if key = (783,6706,12,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,7945558869109512),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S12O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,1,7,8,12,1,1,0] [0],.land 783 6706 14 0],[0,1,-5,262490682985423]⟩
def localLedger : Ledger := fun key => if key = (783,6706,14,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(262490682985423,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S14O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,1,7,8,12,1,1,0] [0],.land 783 6706 15 0,.corner [1,72057594037927936,7,0,2,10,1,7,8,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-7,13873554824896927,-5,587948894520890]⟩
def localLedger : Ledger := fun key => if key = (783,6706,15,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(587948894520890,8610882487532388),(-5439393586742557,0),(8610882487532388,13873554824896927),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S15O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6706 17 0,.corner [1,72057594037927936,7,0,2,10,1,7,8,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,13899803244677123]⟩
def localLedger : Ledger := fun key => if key = (783,6706,17,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,13899803244677123),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S17O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,1,7,8,12,1,1,0] [0],.land 783 6706 19 0,.corner [1,72057594037927936,7,0,2,10,1,7,8,12,1,4,0] [0]],[0,1,2,-7,15871034566184712,-5,715266016274624]⟩
def localLedger : Ledger := fun key => if key = (783,6706,19,0) then some [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-10878787173485114,-5439393586742557),(715266016274624,8610882487532388),(-5439393586742557,0),(8610882487532388,15871034566184712),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S19O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6706 21 0,.corner [1,72057594037927936,7,0,2,10,1,7,8,12,1,4,0] [0]],[0,1,-7,15897282985964908]⟩
def localLedger : Ledger := fun key => if key = (783,6706,21,0) then some [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,15897282985964908),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S21O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6706 25 0,.corner [1,72057594037927936,7,0,2,10,1,7,8,12,1,4,0] [0],.corner [1,72057594037927936,5,0,10,1,4,12,0] [0]],[0,1,-7,17161593281163405,2,-5,14653852099214841]⟩
def localLedger : Ledger := fun key => if key = (783,6706,25,0) then some [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-5439393586742557,0),(8610882487532388,14653852099214841),(-5439393586742557,0),(8610882487532388,17161593281163405),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S25O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 6706 28 0,.corner [1,72057594037927936,5,0,10,1,4,8,0] [0]],[0,1,-5,16308961711646458]⟩
def localLedger : Ledger := fun key => if key = (783,6706,28,0) then some [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-5439393586742557,0),(8610882487532388,16308961711646458),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L6706S28O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0783Block0052 : List (Ledger × CropRoute.Packet × Box) := [(P783L6706S2O0.localLedger,P783L6706S2O0.packet,P783L6706S2O0.box),(P783L6706S3O0.localLedger,P783L6706S3O0.packet,P783L6706S3O0.box),(P783L6706S5O0.localLedger,P783L6706S5O0.packet,P783L6706S5O0.box),(P783L6706S6O0.localLedger,P783L6706S6O0.packet,P783L6706S6O0.box),(P783L6706S7O0.localLedger,P783L6706S7O0.packet,P783L6706S7O0.box),(P783L6706S8O0.localLedger,P783L6706S8O0.packet,P783L6706S8O0.box),(P783L6706S9O0.localLedger,P783L6706S9O0.packet,P783L6706S9O0.box),(P783L6706S10O0.localLedger,P783L6706S10O0.packet,P783L6706S10O0.box),(P783L6706S12O0.localLedger,P783L6706S12O0.packet,P783L6706S12O0.box),(P783L6706S14O0.localLedger,P783L6706S14O0.packet,P783L6706S14O0.box),(P783L6706S15O0.localLedger,P783L6706S15O0.packet,P783L6706S15O0.box),(P783L6706S17O0.localLedger,P783L6706S17O0.packet,P783L6706S17O0.box),(P783L6706S19O0.localLedger,P783L6706S19O0.packet,P783L6706S19O0.box),(P783L6706S21O0.localLedger,P783L6706S21O0.packet,P783L6706S21O0.box),(P783L6706S25O0.localLedger,P783L6706S25O0.packet,P783L6706S25O0.box),(P783L6706S28O0.localLedger,P783L6706S28O0.packet,P783L6706S28O0.box)]
private theorem batchOK_Part0783Block0052 : CropRoute.batchPackets batchRows_Part0783Block0052 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P783L6706S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S2O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S3O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S5O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S6O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S7O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S8O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S9O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S10O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S12O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S14O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S15O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S17O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S19O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S21O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S25O0
namespace FifthStrict.CloudRoute.Crop.P783L6706S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0052 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0052 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L6706S28O0
