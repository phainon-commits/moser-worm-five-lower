import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P302L1120S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(10763603109415485,11032693187150872),(0,1359848396685639),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,1,6,4,0] [0],.land 302 1120 0 0],[0,1,0,-7,12785277629053386,0,-6,1239325765617727,-4,-5154044793776422]⟩
def localLedger : Ledger := fun key => if key = (302,1120,0,0) then some [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-5154044793776422,-4079545190056918),(10763603109415485,11032693187150872),(0,1239325765617727),(11839963420357033,12785277629053386),(-1359848396685640,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1120S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1120S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(10763603109415485,11032693187150872),(0,1359848396685639),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,1,6,4,0] [0],.land 302 1120 1 0],[0,1,0,-7,12785277629053386,0,-6,1239325765617727,-4,-5154044793776422]⟩
def localLedger : Ledger := fun key => if key = (302,1120,1,0) then some [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-5154044793776422,-4079545190056918),(10763603109415485,11032693187150872),(0,1239325765617727),(11839963420357033,12785277629053386),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1120S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1151S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(10763603109415485,11301783264886259),(0,679924198342819),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,8466699397701632,5,0,5,1,6,4,0,63590894640226304,4,0,1,6,4,0] [0],.corner [1,72057594037927936,6,0,10,1,6,4,12,1,3,0] [0],.land 302 1151 0 0],[0,1,2,-8,-2366916143616481,-4,-5205819616244554]⟩
def localLedger : Ledger := fun key => if key = (302,1151,0,0) then some [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-5205819616244554,-4079545190056918),(10763603109415485,11301783264886259),(0,679924198342819),(11839963420357033,12378143575827807),(-2366916143616481,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1151S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1151S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(0,1359848396685639),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,8466699397701632,5,0,5,1,6,4,0,63590894640226304,4,0,1,6,4,0] [0],.land 302 1151 1 0],[0,1,0,-7,12805803955291030,0,-6,1289598187250168,0,-5,11313267083648085,-4,-5205903923629578]⟩
def localLedger : Ledger := fun key => if key = (302,1151,1,0) then some [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-5205903923629578,-4079545190056918),(10763603109415485,11313267083648085),(0,1289598187250168),(11839963420357033,12805803955291030),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1151S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1151S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(0,1359848396685639),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,8466699397701632,5,0,5,1,6,4,0,63590894640226304,4,0,1,6,4,0] [0],.land 302 1151 2 0],[0,1,0,-7,12805778735133117,0,-6,1289565040756911,0,-5,11313226010819483,-4,-5205819616244554]⟩
def localLedger : Ledger := fun key => if key = (302,1151,2,0) then some [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-5205819616244554,-4079545190056918),(10763603109415485,11313226010819483),(0,1289565040756911),(11839963420357033,12805778735133117),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1151S2O0
namespace FifthStrict.CloudRoute.Crop.P302L1152S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(10763603109415485,11301783264886259),(0,679924198342819),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,1,6,4,0,0] [0],.corner [1,72057594037927936,6,0,10,1,6,4,12,1,3,0] [0],.land 302 1152 0 0],[0,1,2,-8,-2009730973426114,0,-5,11212446259798037,-4,-4965067988804433]⟩
def localLedger : Ledger := fun key => if key = (302,1152,0,0) then some [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-4965067988804433,-4079545190056918),(10763603109415485,11212446259798037),(0,679924198342819),(11839963420357033,12378143575827807),(-2009730973426114,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1152S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1152S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(0,1359848396685639),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,1,6,4,0,0] [0],.land 302 1152 1 0],[0,1,0,-7,12622379187939664,0,-6,1039793964271062,0,-5,11212446259798037,-4,-4965067988804433]⟩
def localLedger : Ledger := fun key => if key = (302,1152,1,0) then some [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4965067988804433,-4079545190056918),(10763603109415485,11212446259798037),(0,1039793964271062),(11839963420357033,12622379187939664),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1152S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1161S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(0,1359848396685639),(11839963420357033,12109053498092420),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 302 1161 0 0,.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,-5,11653134652263316]⟩
def localLedger : Ledger := fun key => if key = (302,1161,0,0) then some [(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(10763603109415485,11653134652263316),(0,1359848396685639),(11839963420357033,12109053498092420),(-1359848396685640,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1161S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1161S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(0,1359848396685639),(11839963420357033,12109053498092420),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 302 1161 1 0,.corner [1,72057594037927936,7,0,9,1,11,6,4,12,2,1,5,1,1,1,1,0,0] [0]],[0,1,-5,11653134652263316]⟩
def localLedger : Ledger := fun key => if key = (302,1161,1,0) then some [(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(10763603109415485,11653134652263316),(0,1359848396685639),(11839963420357033,12109053498092420),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1161S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1200S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(0,1359848396685639),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 1200 3 0],[0,1,-9,2641195448986508]⟩
def localLedger : Ledger := fun key => if key = (302,1200,3,0) then some [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(0,1359848396685639),(10763603109415485,11839963420357033),(-2719696793371279,0),(2641195448986508,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1200S3O0
namespace FifthStrict.CloudRoute.Crop.P302L1228S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,6,4,1,4,0] [0],.land 302 1228 0 0],[0,1,-9,2165720532423479]⟩
def localLedger : Ledger := fun key => if key = (302,1228,0,0) then some [(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-1359848396685640,0),(2165720532423479,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1228S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1228S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,6,4,12,1,4,0] [0],.land 302 1228 1 0],[0,1,-9,2170493627452552]⟩
def localLedger : Ledger := fun key => if key = (302,1228,1,0) then some [(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2170493627452552,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1228S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1240S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(121588461362988816,122030601222490594),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(10898148148283178,11032693187150872),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,6,4,12,1,4,0] [0],.land 302 1240 0 0],[0,1,-9,2382254323083393]⟩
def localLedger : Ledger := fun key => if key = (302,1240,0,0) then some [(0,2358079250676146),(121588461362988816,122030601222490594),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(10898148148283178,11032693187150872),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2382254323083393,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1240S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1240S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(121588461362988816,122030601222490594),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(10763603109415485,10898148148283178),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,6,4,12,1,1,0] [0],.land 302 1240 1 0],[0,1,-9,2171414523504356]⟩
def localLedger : Ledger := fun key => if key = (302,1240,1,0) then some [(0,2358079250676146),(121588461362988816,122030601222490594),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(10763603109415485,10898148148283178),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2171414523504356,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1240S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1245S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,1,11,6,4,0] [0],.land 302 1245 3 0],[0,1,-9,2633259746155111]⟩
def localLedger : Ledger := fun key => if key = (302,1245,3,0) then some [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2633259746155111,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1245S3O0
namespace FifthStrict.CloudRoute.Crop.P302L1253S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(121588461362988816,122030601222490594),(5305678314021330,7074237752028440),(-679924198342820,0),(10898148148283178,11032693187150872),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,6,4,1,3,0] [0],.land 302 1253 0 0,.corner [1,72057594037927936,7,0,8,10,1,6,4,12,1,3,0] [0]],[0,1,-9,2296774561004020,2,-6,2684236170481304]⟩
def localLedger : Ledger := fun key => if key = (302,1253,0,0) then some [(2358079250676146,3537118876014219),(121588461362988816,122030601222490594),(5305678314021330,7074237752028440),(-679924198342820,0),(10898148148283178,11032693187150872),(1359848396685639,2684236170481304),(10763603109415485,11301783264886259),(-1359848396685640,0),(2296774561004020,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1253S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0302Block0006 : List (Ledger × CropRoute.Packet × Box) := [(P302L1120S0O0.localLedger,P302L1120S0O0.packet,P302L1120S0O0.box),(P302L1120S1O0.localLedger,P302L1120S1O0.packet,P302L1120S1O0.box),(P302L1151S0O0.localLedger,P302L1151S0O0.packet,P302L1151S0O0.box),(P302L1151S1O0.localLedger,P302L1151S1O0.packet,P302L1151S1O0.box),(P302L1151S2O0.localLedger,P302L1151S2O0.packet,P302L1151S2O0.box),(P302L1152S0O0.localLedger,P302L1152S0O0.packet,P302L1152S0O0.box),(P302L1152S1O0.localLedger,P302L1152S1O0.packet,P302L1152S1O0.box),(P302L1161S0O0.localLedger,P302L1161S0O0.packet,P302L1161S0O0.box),(P302L1161S1O0.localLedger,P302L1161S1O0.packet,P302L1161S1O0.box),(P302L1200S3O0.localLedger,P302L1200S3O0.packet,P302L1200S3O0.box),(P302L1228S0O0.localLedger,P302L1228S0O0.packet,P302L1228S0O0.box),(P302L1228S1O0.localLedger,P302L1228S1O0.packet,P302L1228S1O0.box),(P302L1240S0O0.localLedger,P302L1240S0O0.packet,P302L1240S0O0.box),(P302L1240S1O0.localLedger,P302L1240S1O0.packet,P302L1240S1O0.box),(P302L1245S3O0.localLedger,P302L1245S3O0.packet,P302L1245S3O0.box),(P302L1253S0O0.localLedger,P302L1253S0O0.packet,P302L1253S0O0.box)]
private theorem batchOK_Part0302Block0006 : CropRoute.batchPackets batchRows_Part0302Block0006 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P302L1120S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1120S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1120S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1120S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1151S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1151S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1151S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1151S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1151S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1151S2O0
namespace FifthStrict.CloudRoute.Crop.P302L1152S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1152S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1152S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1152S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1161S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1161S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1161S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1161S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1200S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1200S3O0
namespace FifthStrict.CloudRoute.Crop.P302L1228S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1228S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1228S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1228S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1240S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1240S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1240S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1240S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1245S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1245S3O0
namespace FifthStrict.CloudRoute.Crop.P302L1253S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0006 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0006 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1253S0O0
