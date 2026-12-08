import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P264L109S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,3,4,1,4,0] [6,0,0],.corner [1,72057594037927936,6,9,8,10,1,3,4,0] [0],.corner [1,72057594037927936,5,9,8,1,3,4,0] [6,0,0]],[0,1,2,-3,10611356628042660,-2,137947636164554584]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P264L109S0O0
namespace FifthStrict.CloudRoute.Crop.P264L109S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,3,4,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,9,8,2,5,10,1,6,4,2,3,7,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,4,9,8,2,10,1,6,2,0,4,1,1,9,1,0,0] [0],.land 264 109 1 0,.corner [1,72057594037927936,7,9,8,2,10,1,6,4,2,3,6,1,1,1,1,0,0] [0]],[0,1,2,3,-9,-3799605580531225,-8,-8106647223461002,4,-7,-375550489182813,-7,-2174100110034151]⟩
def localLedger : Ledger := fun key => if key = (264,109,1,0) then some [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-2174100110034151,-375550489182813),(-8106647223461002,-5439393586742557),(-3799605580531225,0)] else (none)
end FifthStrict.CloudRoute.Crop.P264L109S1O0
namespace FifthStrict.CloudRoute.Crop.P264L109S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(0,7074237752028440),(-24477271140341506,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,10,1,3,4,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,9,8,2,10,1,6,4,2,0,3,1,1,8,1,0,0] [0],.land 264 109 2 0],[0,1,1,2,-9,-1620864961441032,-8,-8556144656797417,1,-7,-179062400608310,-7,-2045697800914206]⟩
def localLedger : Ledger := fun key => if key = (264,109,2,0) then some [(57772941641565597,58951981266903670),(134410517288540364,141484755040568805),(0,7074237752028440),(-24477271140341506,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-2045697800914206,-179062400608310),(-8556144656797417,-5439393586742557),(-1620864961441032,0)] else (none)
end FifthStrict.CloudRoute.Crop.P264L109S2O0
namespace FifthStrict.CloudRoute.Crop.P264L109S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(0,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,8,10,1,3,1,3,0] [0],.corner [1,72057594037927936,8,4,0,9,8,5,10,1,3,2,0,4,1,1,0,1,0,0] [0]],[0,1,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P264L109S3O0
namespace FifthStrict.CloudRoute.Crop.P264L109S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(0,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,8,5,10,1,3,2,0,3,1,1,0,1,0,0] [0],.land 264 109 4 0],[0,1,-7,-3130674038374869]⟩
def localLedger : Ledger := fun key => if key = (264,109,4,0) then some [(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(0,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-3130674038374869,0),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P264L109S4O0
namespace FifthStrict.CloudRoute.Crop.P264L109S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(0,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,8,5,10,1,3,2,0,3,1,1,0,1,0,0] [0],.land 264 109 5 0],[0,1,-7,-3774600154248183]⟩
def localLedger : Ledger := fun key => if key = (264,109,5,0) then some [(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(0,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-3774600154248183,0),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P264L109S5O0
namespace FifthStrict.CloudRoute.Crop.P264L109S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,3,4,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,2,5,1,6,4,2,1,4,1,1,5,1,0,0] [0],.land 264 109 6 0],[0,1,2,-8,-10138493393073296,-7,-2004263963766457,0,-5,5535876543431521]⟩
def localLedger : Ledger := fun key => if key = (264,109,6,0) then some [(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,5535876543431521),(-21757574346970227,-16318180760227671),(-2004263963766457,0),(-10138493393073296,-5439393586742557),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P264L109S6O0
namespace FifthStrict.CloudRoute.Crop.P264L109S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,3,4,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,8,5,1,6,4,2,2,5,1,1,1,1,0,0] [0],.land 264 109 7 0],[0,1,2,-8,-10797435590968174,-7,-2726908677670565,0,-5,5817990671001294]⟩
def localLedger : Ledger := fun key => if key = (264,109,7,0) then some [(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,5817990671001294),(-21757574346970227,-16318180760227671),(-2726908677670565,0),(-10797435590968174,-5439393586742557),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P264L109S7O0
namespace FifthStrict.CloudRoute.Crop.P264L109S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,11,4,2,2,5,1,1,1,1,0,0] [0],.land 264 109 8 0,.corner [1,72057594037927936,5,9,8,5,1,4,0] [0]],[0,1,-7,-2704334474610363,2,-5,6209778618424614]⟩
def localLedger : Ledger := fun key => if key = (264,109,8,0) then some [(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6209778618424614),(-21757574346970227,-16318180760227671),(-2704334474610363,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P264L109S8O0
namespace FifthStrict.CloudRoute.Crop.P264L109S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,11,4,2,0,3,1,1,8,1,0,0] [0],.land 264 109 9 0],[0,1,-7,-2805921991260974]⟩
def localLedger : Ledger := fun key => if key = (264,109,9,0) then some [(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-2805921991260974,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P264L109S9O0
namespace FifthStrict.CloudRoute.Crop.P264L109S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,8,5,1,11,1,3,0] [0],.land 264 109 10 0,.corner [1,72057594037927936,7,4,0,8,2,5,1,11,2,0,4,1,1,0,1,0,0] [0]],[0,1,2,-9,-367478597498684,-7,-3130674038374869]⟩
def localLedger : Ledger := fun key => if key = (264,109,10,0) then some [(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-3130674038374869,0),(-5439393586742557,0),(-4305441243766195,-367478597498684)] else (none)
end FifthStrict.CloudRoute.Crop.P264L109S10O0
namespace FifthStrict.CloudRoute.Crop.P264L109S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,8,5,1,11,1,3,0] [0],.land 264 109 11 0],[0,1,-7,-3774600154248183]⟩
def localLedger : Ledger := fun key => if key = (264,109,11,0) then some [(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-3774600154248183,0),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P264L109S11O0
namespace FifthStrict.CloudRoute.Crop.P264L109S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,0,8,5,1,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,4,0,2,5,1,0] [0],.corner [1,72057594037927936,7,4,0,9,8,5,1,11,2,0,4,1,1,0,1,0,0] [0]],[0,1,2,3,-5,5381801554707742,-1,57772941641565597,-2,130873398412526144,3,-3,21222713256085320]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P264L109S12O0
namespace FifthStrict.CloudRoute.Crop.P264L109S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,9,8,5,1,11,1,4,0] [0],.land 264 109 13 0],[0,1,-7,-3668319526497882]⟩
def localLedger : Ledger := fun key => if key = (264,109,13,0) then some [(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-3668319526497882,0),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P264L109S13O0
namespace FifthStrict.CloudRoute.Crop.P264L295S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 264 295 6 0,.corner [1,72057594037927936,8,0,9,8,2,10,1,6,4,2,4,7,1,1,1,1,0,2,3,5,1,1,2,1,0,0] [0]],[0,1,-7,-22097902363611]⟩
def localLedger : Ledger := fun key => if key = (264,295,6,0) then some [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,-22097902363611),(-5439393586742557,-2719696793371279),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P264L295S6O0
namespace FifthStrict.CloudRoute.Crop.P264L295S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 264 295 8 0,.corner [1,72057594037927936,7,0,9,2,10,1,6,4,2,2,5,1,1,10,1,0,0] [0]],[0,1,-7,-249125440443268]⟩
def localLedger : Ledger := fun key => if key = (264,295,8,0) then some [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,-249125440443268),(-5439393586742557,-2719696793371279),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P264L295S8O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0264Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P264L109S0O0.localLedger,P264L109S0O0.packet,P264L109S0O0.box),(P264L109S1O0.localLedger,P264L109S1O0.packet,P264L109S1O0.box),(P264L109S2O0.localLedger,P264L109S2O0.packet,P264L109S2O0.box),(P264L109S3O0.localLedger,P264L109S3O0.packet,P264L109S3O0.box),(P264L109S4O0.localLedger,P264L109S4O0.packet,P264L109S4O0.box),(P264L109S5O0.localLedger,P264L109S5O0.packet,P264L109S5O0.box),(P264L109S6O0.localLedger,P264L109S6O0.packet,P264L109S6O0.box),(P264L109S7O0.localLedger,P264L109S7O0.packet,P264L109S7O0.box),(P264L109S8O0.localLedger,P264L109S8O0.packet,P264L109S8O0.box),(P264L109S9O0.localLedger,P264L109S9O0.packet,P264L109S9O0.box),(P264L109S10O0.localLedger,P264L109S10O0.packet,P264L109S10O0.box),(P264L109S11O0.localLedger,P264L109S11O0.packet,P264L109S11O0.box),(P264L109S12O0.localLedger,P264L109S12O0.packet,P264L109S12O0.box),(P264L109S13O0.localLedger,P264L109S13O0.packet,P264L109S13O0.box),(P264L295S6O0.localLedger,P264L295S6O0.packet,P264L295S6O0.box),(P264L295S8O0.localLedger,P264L295S8O0.packet,P264L295S8O0.box)]
private theorem batchOK_Part0264Block0000 : CropRoute.batchPackets batchRows_Part0264Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P264L109S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S0O0
namespace FifthStrict.CloudRoute.Crop.P264L109S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S1O0
namespace FifthStrict.CloudRoute.Crop.P264L109S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S2O0
namespace FifthStrict.CloudRoute.Crop.P264L109S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S3O0
namespace FifthStrict.CloudRoute.Crop.P264L109S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S4O0
namespace FifthStrict.CloudRoute.Crop.P264L109S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S5O0
namespace FifthStrict.CloudRoute.Crop.P264L109S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S6O0
namespace FifthStrict.CloudRoute.Crop.P264L109S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S7O0
namespace FifthStrict.CloudRoute.Crop.P264L109S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S8O0
namespace FifthStrict.CloudRoute.Crop.P264L109S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S9O0
namespace FifthStrict.CloudRoute.Crop.P264L109S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S10O0
namespace FifthStrict.CloudRoute.Crop.P264L109S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S11O0
namespace FifthStrict.CloudRoute.Crop.P264L109S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S12O0
namespace FifthStrict.CloudRoute.Crop.P264L109S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L109S13O0
namespace FifthStrict.CloudRoute.Crop.P264L295S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L295S6O0
namespace FifthStrict.CloudRoute.Crop.P264L295S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0264Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0264Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P264L295S8O0
