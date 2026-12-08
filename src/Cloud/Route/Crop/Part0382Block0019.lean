import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P382L10105S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [2,43694123154127104,7,2,10,1,11,4,12,0,2,0,3,1,1,10,1,0,0,28363470883800832,7,10,1,11,4,0,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,4,0] [0],.corner [1,72057594037927936,7,0,9,2,10,1,6,7,1,4,0] [0],.corner [3,5952249915751424,6,10,1,6,0,9,2,0,14652598170266368,7,2,10,1,11,4,12,0,0,51452745951910144,7,10,1,11,4,0,9,2,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,5,6,7,2,0,4,1,1,9,1,0,0] [0]],[0,0,1,2,-7,15069044353181679,-3,5305678314021330,0,-1,11790396253380733,-3,3537118876014220,0,0,0,3,-3,6189958033024885,0,-8,679924198342819,0,-1,10611356628042660,4,-7,15069044353181679,-3,5305678314021330,0,-1,11790396253380733,-3,3537118876014220,-2,166244587172668345]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P382L10105S9O0
namespace FifthStrict.CloudRoute.Crop.P382L10127S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(12916323731298582,15069044353181679),(0,1359848396685639),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,10,3,1,11,6,7,2,1,6,1,1,2,1,2,1,5,1,1,10,1,0,0,0] [0],.land 382 10127 2 0],[0,1,-5,6262336706939937]⟩
def localLedger : Ledger := fun key => if key = (382,10127,2,0) then some [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6262336706939937,8610882487532388),(2719696793371278,5439393586742556),(12916323731298582,15069044353181679),(0,1359848396685639),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10127S2O0
namespace FifthStrict.CloudRoute.Crop.P382L10127S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,1359848396685639),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,3,1,6,7,2,0,3,1,1,9,1,0,0] [0],.land 382 10127 4 0],[0,1,-5,5749749247143614]⟩
def localLedger : Ledger := fun key => if key = (382,10127,4,0) then some [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(5749749247143614,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,1359848396685639),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10127S4O0
namespace FifthStrict.CloudRoute.Crop.P382L10132S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 382 10132 1 0,.corner [2,52555848847206656,6,0,2,10,1,11,4,2,1,4,1,1,10,1,0,0,19501745190721280,5,0,2,1,11,4,0] [0]],[0,1,-5,7837889691522100]⟩
def localLedger : Ledger := fun key => if key = (382,10132,1,0) then some [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,7837889691522100),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10132S1O0
namespace FifthStrict.CloudRoute.Crop.P382L10132S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 382 10132 2 0,.corner [2,52555848847206656,6,0,2,10,1,11,4,2,1,4,1,1,10,1,0,0,19501745190721280,5,0,2,1,11,4,0] [4,0,0]],[0,1,-5,6794745049128274]⟩
def localLedger : Ledger := fun key => if key = (382,10132,2,0) then some [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,6794745049128274),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10132S2O0
namespace FifthStrict.CloudRoute.Crop.P382L10132S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 382 10132 3 0,.corner [2,52555848847206656,6,0,2,10,1,11,4,2,1,4,1,1,10,1,0,0,19501745190721280,5,0,2,1,11,4,0] [4,0,0]],[0,1,-5,6794745049128274]⟩
def localLedger : Ledger := fun key => if key = (382,10132,3,0) then some [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,6794745049128274),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10132S3O0
namespace FifthStrict.CloudRoute.Crop.P382L10132S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 382 10132 4 0,.corner [2,52555848847206656,6,0,2,10,1,11,4,2,1,4,1,1,10,1,0,0,19501745190721280,5,0,2,1,11,4,0] [4,9,1,0,12,0,0,0,0]],[0,1,-5,5909926793506465]⟩
def localLedger : Ledger := fun key => if key = (382,10132,4,0) then some [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5909926793506465),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10132S4O0
namespace FifthStrict.CloudRoute.Crop.P382L10132S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 382 10132 5 0,.corner [2,52555848847206656,6,0,2,10,1,11,4,2,1,4,1,1,10,1,0,0,19501745190721280,5,0,2,1,11,4,0] [4,9,1,0,12,0,0,0,0]],[0,1,-5,5909926793506465]⟩
def localLedger : Ledger := fun key => if key = (382,10132,5,0) then some [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5909926793506465),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10132S5O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 382 10134 1 0,.corner [1,72057594037927936,7,0,9,8,10,1,11,4,2,1,5,1,1,8,1,0,0] [0]],[0,1,-5,6856248367367467]⟩
def localLedger : Ledger := fun key => if key = (382,10134,1,0) then some [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,6856248367367467),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10134S1O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 382 10134 2 0,.corner [1,72057594037927936,6,0,9,8,1,11,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-5,6856248367367467]⟩
def localLedger : Ledger := fun key => if key = (382,10134,2,0) then some [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,6856248367367467),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10134S2O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 382 10134 3 0,.corner [1,72057594037927936,8,0,9,8,10,1,11,6,4,2,1,5,1,1,8,1,0,0] [0]],[0,1,-5,7899393730337233]⟩
def localLedger : Ledger := fun key => if key = (382,10134,3,0) then some [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,7899393730337233),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10134S3O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,1,11,4,2,0,3,1,1,9,1,0,0] [0],.land 382 10134 4 0],[0,1,-7,4544420974968922,0,-5,5971430832321598]⟩
def localLedger : Ledger := fun key => if key = (382,10134,4,0) then some [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,5971430832321598),(0,2719696793371278),(4544420974968922,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10134S4O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 382 10134 5 0,.corner [1,72057594037927936,6,0,9,8,1,11,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-5,5971430832321598]⟩
def localLedger : Ledger := fun key => if key = (382,10134,5,0) then some [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,5971430832321598),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10134S5O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 382 10134 10 0,.corner [1,72057594037927936,8,0,9,2,10,1,11,6,7,1,7,0] [0]],[0,1,-7,16606989038283566]⟩
def localLedger : Ledger := fun key => if key = (382,10134,10,0) then some [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,16606989038283566),(1359848396685639,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10134S10O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,10,1,11,5,6,4,2,0,5,1,1,9,1,2,2,5,1,1,10,1,0,0,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,11,5,6,2,1,5,1,1,2,1,0,0] [6,2,0,0,0]],[0,1,-2,166244587172668345]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P382L10134S12O0
namespace FifthStrict.CloudRoute.Crop.P382L10355S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 382 10355 5 0,.corner [1,72057594037927936,7,0,2,3,1,5,6,12,2,0,4,1,1,2,1,0,0] [0]],[0,1,-7,12695264003157147]⟩
def localLedger : Ledger := fun key => if key = (382,10355,5,0) then some [(9432317002704587,11790396253380733),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(9518938776799473,10878787173485113),(10763603109415485,12695264003157147),(0,1359848396685639),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P382L10355S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0382Block0019 : List (Ledger × CropRoute.Packet × Box) := [(P382L10105S9O0.localLedger,P382L10105S9O0.packet,P382L10105S9O0.box),(P382L10127S2O0.localLedger,P382L10127S2O0.packet,P382L10127S2O0.box),(P382L10127S4O0.localLedger,P382L10127S4O0.packet,P382L10127S4O0.box),(P382L10132S1O0.localLedger,P382L10132S1O0.packet,P382L10132S1O0.box),(P382L10132S2O0.localLedger,P382L10132S2O0.packet,P382L10132S2O0.box),(P382L10132S3O0.localLedger,P382L10132S3O0.packet,P382L10132S3O0.box),(P382L10132S4O0.localLedger,P382L10132S4O0.packet,P382L10132S4O0.box),(P382L10132S5O0.localLedger,P382L10132S5O0.packet,P382L10132S5O0.box),(P382L10134S1O0.localLedger,P382L10134S1O0.packet,P382L10134S1O0.box),(P382L10134S2O0.localLedger,P382L10134S2O0.packet,P382L10134S2O0.box),(P382L10134S3O0.localLedger,P382L10134S3O0.packet,P382L10134S3O0.box),(P382L10134S4O0.localLedger,P382L10134S4O0.packet,P382L10134S4O0.box),(P382L10134S5O0.localLedger,P382L10134S5O0.packet,P382L10134S5O0.box),(P382L10134S10O0.localLedger,P382L10134S10O0.packet,P382L10134S10O0.box),(P382L10134S12O0.localLedger,P382L10134S12O0.packet,P382L10134S12O0.box),(P382L10355S5O0.localLedger,P382L10355S5O0.packet,P382L10355S5O0.box)]
private theorem batchOK_Part0382Block0019 : CropRoute.batchPackets batchRows_Part0382Block0019 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P382L10105S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10105S9O0
namespace FifthStrict.CloudRoute.Crop.P382L10127S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10127S2O0
namespace FifthStrict.CloudRoute.Crop.P382L10127S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10127S4O0
namespace FifthStrict.CloudRoute.Crop.P382L10132S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10132S1O0
namespace FifthStrict.CloudRoute.Crop.P382L10132S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10132S2O0
namespace FifthStrict.CloudRoute.Crop.P382L10132S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10132S3O0
namespace FifthStrict.CloudRoute.Crop.P382L10132S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10132S4O0
namespace FifthStrict.CloudRoute.Crop.P382L10132S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10132S5O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10134S1O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10134S2O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10134S3O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10134S4O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10134S5O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10134S10O0
namespace FifthStrict.CloudRoute.Crop.P382L10134S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10134S12O0
namespace FifthStrict.CloudRoute.Crop.P382L10355S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0019 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0019 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L10355S5O0
