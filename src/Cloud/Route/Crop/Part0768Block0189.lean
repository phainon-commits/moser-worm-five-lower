import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L28946S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-15638256561884852),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,31004612672314624,8,9,6,2,10,1,3,12,0,0,22432307364745472,6,2,1,8,4,0,6,0,18620674000867840,7,9,6,2,1,3,12,0,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P768L28946S1O0
namespace FifthStrict.CloudRoute.Crop.P768L28946S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-15638256561884852),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,10,1,3,4,0] [0],.land 768 28946 2 0],[0,1,-9,-4101967171449715]⟩
def localLedger : Ledger := fun key => if key = (768,28946,2,0) then some [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-15638256561884852),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4101967171449715,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28946S2O0
namespace FifthStrict.CloudRoute.Crop.P768L28946S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-15638256561884852),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 28946 6 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,4,0] [0]],[0,1,-9,-3178796981977158]⟩
def localLedger : Ledger := fun key => if key = (768,28946,6,0) then some [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-15638256561884852),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-3178796981977158)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28946S6O0
namespace FifthStrict.CloudRoute.Crop.P768L28959S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74869016208967662,75458536021636699),(350174768725407793,350616908584909570),(7074237752028440,8842797190035550),(-14958332363542032,-14278408165199213),(-9687242798473938,-9418152720738551),(-15298294462713442,-14958332363542032),(-11839963420357035,-11301783264886261),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 28959 0 0,.corner [1,72057594037927936,7,0,9,6,2,1,11,12,0] [0]],[0,1,-9,-2210446681042821]⟩
def localLedger : Ledger := fun key => if key = (768,28959,0,0) then some [(74869016208967662,75458536021636699),(350174768725407793,350616908584909570),(7074237752028440,8842797190035550),(-14958332363542032,-14278408165199213),(-9687242798473938,-9418152720738551),(-15298294462713442,-14958332363542032),(-11839963420357035,-11301783264886261),(-3399620991714099,-2719696793371279),(-3229080932824647,-2210446681042821)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28959S0O0
namespace FifthStrict.CloudRoute.Crop.P768L28965S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,10,1,3,4,0] [0],.land 768 28965 5 0],[0,1,-9,-4072267192915102]⟩
def localLedger : Ledger := fun key => if key = (768,28965,5,0) then some [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4072267192915102,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28965S5O0
namespace FifthStrict.CloudRoute.Crop.P768L28965S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 28965 12 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,4,1,6,0] [0]],[0,1,-9,-3178847422292984]⟩
def localLedger : Ledger := fun key => if key = (768,28965,12,0) then some [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-3178847422292984)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28965S12O0
namespace FifthStrict.CloudRoute.Crop.P768L28965S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 28965 13 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,4,1,6,0] [0]],[0,1,-9,-3162304439853757]⟩
def localLedger : Ledger := fun key => if key = (768,28965,13,0) then some [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-3162304439853757)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28965S13O0
namespace FifthStrict.CloudRoute.Crop.P768L28965S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 28965 14 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,4,0] [0]],[0,1,-9,-3195170629070396]⟩
def localLedger : Ledger := fun key => if key = (768,28965,14,0) then some [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-3195170629070396)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28965S14O0
namespace FifthStrict.CloudRoute.Crop.P768L28965S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 28965 15 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,4,0] [0]],[0,1,-9,-3176381611425007]⟩
def localLedger : Ledger := fun key => if key = (768,28965,15,0) then some [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-3176381611425007)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28965S15O0
namespace FifthStrict.CloudRoute.Crop.P768L28970S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 28970 11 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,4,1,3,0] [0]],[0,1,-9,-3178872642450898]⟩
def localLedger : Ledger := fun key => if key = (768,28970,11,0) then some [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-3178872642450898)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28970S11O0
namespace FifthStrict.CloudRoute.Crop.P768L28970S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 28970 12 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,4,1,6,0] [0]],[0,1,-9,-3162330380587611]⟩
def localLedger : Ledger := fun key => if key = (768,28970,12,0) then some [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-3162330380587611)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28970S12O0
namespace FifthStrict.CloudRoute.Crop.P768L28970S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 28970 13 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,4,0] [0]],[0,1,-9,-3195196569804250]⟩
def localLedger : Ledger := fun key => if key = (768,28970,13,0) then some [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-3195196569804250)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28970S13O0
namespace FifthStrict.CloudRoute.Crop.P768L28970S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 28970 14 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,4,0] [0]],[0,1,-9,-3176407552158860]⟩
def localLedger : Ledger := fun key => if key = (768,28970,14,0) then some [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-3176407552158860)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28970S14O0
namespace FifthStrict.CloudRoute.Crop.P768L28974S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,10,1,8,4,1,3,0] [0],.land 768 28974 1 0],[0,1,-9,-6407044208438786]⟩
def localLedger : Ledger := fun key => if key = (768,28974,1,0) then some [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-6407044208438786,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28974S1O0
namespace FifthStrict.CloudRoute.Crop.P768L28974S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 28974 4 0,.corner [1,72057594037927936,7,0,9,6,2,1,11,12,2,0,4,1,1,9,1,0,0] [0]],[0,1,-9,-1011282215462134]⟩
def localLedger : Ledger := fun key => if key = (768,28974,4,0) then some [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-1011282215462134)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28974S4O0
namespace FifthStrict.CloudRoute.Crop.P768L28974S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 28974 6 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0]],[0,1,-9,-907563235179881,2,-4,-13652082206741653]⟩
def localLedger : Ledger := fun key => if key = (768,28974,6,0) then some [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-16318180760227671,-13652082206741653),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-907563235179881)] else (none)
end FifthStrict.CloudRoute.Crop.P768L28974S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0768Block0189 : List (Ledger × CropRoute.Packet × Box) := [(P768L28946S1O0.localLedger,P768L28946S1O0.packet,P768L28946S1O0.box),(P768L28946S2O0.localLedger,P768L28946S2O0.packet,P768L28946S2O0.box),(P768L28946S6O0.localLedger,P768L28946S6O0.packet,P768L28946S6O0.box),(P768L28959S0O0.localLedger,P768L28959S0O0.packet,P768L28959S0O0.box),(P768L28965S5O0.localLedger,P768L28965S5O0.packet,P768L28965S5O0.box),(P768L28965S12O0.localLedger,P768L28965S12O0.packet,P768L28965S12O0.box),(P768L28965S13O0.localLedger,P768L28965S13O0.packet,P768L28965S13O0.box),(P768L28965S14O0.localLedger,P768L28965S14O0.packet,P768L28965S14O0.box),(P768L28965S15O0.localLedger,P768L28965S15O0.packet,P768L28965S15O0.box),(P768L28970S11O0.localLedger,P768L28970S11O0.packet,P768L28970S11O0.box),(P768L28970S12O0.localLedger,P768L28970S12O0.packet,P768L28970S12O0.box),(P768L28970S13O0.localLedger,P768L28970S13O0.packet,P768L28970S13O0.box),(P768L28970S14O0.localLedger,P768L28970S14O0.packet,P768L28970S14O0.box),(P768L28974S1O0.localLedger,P768L28974S1O0.packet,P768L28974S1O0.box),(P768L28974S4O0.localLedger,P768L28974S4O0.packet,P768L28974S4O0.box),(P768L28974S6O0.localLedger,P768L28974S6O0.packet,P768L28974S6O0.box)]
private theorem batchOK_Part0768Block0189 : CropRoute.batchPackets batchRows_Part0768Block0189 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P768L28946S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28946S1O0
namespace FifthStrict.CloudRoute.Crop.P768L28946S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28946S2O0
namespace FifthStrict.CloudRoute.Crop.P768L28946S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28946S6O0
namespace FifthStrict.CloudRoute.Crop.P768L28959S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28959S0O0
namespace FifthStrict.CloudRoute.Crop.P768L28965S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28965S5O0
namespace FifthStrict.CloudRoute.Crop.P768L28965S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28965S12O0
namespace FifthStrict.CloudRoute.Crop.P768L28965S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28965S13O0
namespace FifthStrict.CloudRoute.Crop.P768L28965S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28965S14O0
namespace FifthStrict.CloudRoute.Crop.P768L28965S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28965S15O0
namespace FifthStrict.CloudRoute.Crop.P768L28970S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28970S11O0
namespace FifthStrict.CloudRoute.Crop.P768L28970S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28970S12O0
namespace FifthStrict.CloudRoute.Crop.P768L28970S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28970S13O0
namespace FifthStrict.CloudRoute.Crop.P768L28970S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28970S14O0
namespace FifthStrict.CloudRoute.Crop.P768L28974S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28974S1O0
namespace FifthStrict.CloudRoute.Crop.P768L28974S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28974S4O0
namespace FifthStrict.CloudRoute.Crop.P768L28974S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0768Block0189 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0768Block0189 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L28974S6O0
