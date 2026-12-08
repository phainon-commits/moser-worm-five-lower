import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P0L206S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,5,6,1,0] [0],.land 0 206 0 0],[0,1,-7,-14265644693639266]⟩
def localLedger : Ledger := fun key => if key = (0,206,0,0) then some [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14265644693639266,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L206S0O0
namespace FifthStrict.CloudRoute.Crop.P0L206S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,2,10,1,0] [0],.corner [2,59233346039742208,4,4,9,2,1,0,12824247998185728,4,4,2,10,1,0] [4,0,10,0,0],.corner [1,72057594037927936,6,4,9,2,5,10,1,2,1,4,1,1,2,1,0,0] [0]],[0,1,-3,3537118876014220,2,1,-3,3537118876014220,-2,38908307636156421]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L206S1O0
namespace FifthStrict.CloudRoute.Crop.P0L206S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 206 2 0,.corner [1,72057594037927936,6,4,9,2,10,1,7,1,5,0] [0]],[0,1,-7,-9519040197863082]⟩
def localLedger : Ledger := fun key => if key = (0,206,2,0) then some [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9519040197863082),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L206S2O0
namespace FifthStrict.CloudRoute.Crop.P0L208S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.land 0 208 0 0,.corner [2,57564674468643328,4,4,9,2,1,0,14492919569284608,5,4,9,2,10,1,0] [0]],[0,1,-7,-14026196588075291,2,-5,-8914938152486709]⟩
def localLedger : Ledger := fun key => if key = (0,208,0,0) then some [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8914938152486709),(-19037877553598949,-16318180760227671),(-14026196588075291,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L208S0O0
namespace FifthStrict.CloudRoute.Crop.P0L208S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.land 0 208 1 0],[0,1,-7,-14166298888739175]⟩
def localLedger : Ledger := fun key => if key = (0,208,1,0) then some [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14166298888739175,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L208S1O0
namespace FifthStrict.CloudRoute.Crop.P0L208S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,57564674468643328,4,4,9,2,1,0,14492919569284608,5,4,9,2,10,1,0] [0],.corner [1,72057594037927936,5,4,9,8,5,1,0] [0],.corner [2,65565916368260352,4,4,9,2,1,0,6491677669667584,5,4,5,10,1,12,0] [0],.corner [1,72057594037927936,5,4,5,10,1,12,0] [0],.corner [1,72057594037927936,5,4,9,5,1,12,0] [0],.corner [1,72057594037927936,3,4,5,1,0] [0],.corner [1,72057594037927936,4,4,9,5,1,0] [0],.corner [1,72057594037927936,4,4,9,2,1,0] [0],.corner [1,72057594037927936,5,4,8,5,1,7,0] [0],.corner [1,72057594037927936,4,4,8,5,1,0] [0],.corner [1,72057594037927936,6,4,9,2,5,6,1,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,4,9,2,5,1,0] [0],.corner [2,55986943865027584,5,4,9,2,5,1,0,16070650172900352,5,4,9,2,10,1,0] [2,6,0,0,0]],[0,0,1,0,0,0,0,0,0,0,2,3,4,-3,4421398595017775,-4,-22437498545313047,5,3,6,-3,4421398595017775,-4,-22437498545313047,-5,-10225422953944712,7,-3,5305678314021330,6,-5,-9687242798473938,-8,-5609374636328262,-9,-2421810699618486,0,0,8,9,-5,-9687242798473938,-8,-5609374636328262,-9,-2421810699618486,-2,37139748198149311,-1,65436699206263074,-8,-5779355685913967,-9,-2690900777353873,-1,64847179393594037,-8,-6119317785085377,-7,-15069044353181680,-9,-3229080932824647,-1,63668139768255964,0,0,10,0,0,0,0,0,0,0,4,7,-3,5305678314021330,11,-5,-9687242798473938,-8,-5609374636328262,-9,-2421810699618486,12,-2,37139748198149311,-1,65436699206263074,-8,-5779355685913967,-9,-2690900777353873,-1,64847179393594037,-8,-6119317785085377,-7,-15069044353181680,-9,-3229080932824647,-1,63668139768255964,-6,-19037877553598949,0,0,9,0,0,0,0,0,0,0,8,9,-5,-9687242798473938,-8,-5609374636328262,-9,-2421810699618486,0,0,8,9,-5,-9687242798473938,-8,-5609374636328262,-9,-2421810699618486,-2,40676867074163531,-1,65436699206263074,-8,-5779355685913967,-9,-2690900777353873,-1,64847179393594037,-8,-6119317785085377,-7,-15069044353181680,-9,-3229080932824647,-1,63668139768255964,11,-6,-19037877553598949,-2,38908307636156421]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L208S2O0
namespace FifthStrict.CloudRoute.Crop.P0L208S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 208 3 0,.corner [1,72057594037927936,6,4,9,2,10,1,7,1,5,0] [0]],[0,1,-7,-9758603595577518]⟩
def localLedger : Ledger := fun key => if key = (0,208,3,0) then some [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9758603595577518),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L208S3O0
namespace FifthStrict.CloudRoute.Crop.P0L238S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(1768559438007110,3537118876014220),(-23117422743655867,-21757574346970227),(-9149062643003164,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.corner [2,55559364249622272,5,4,9,2,1,12,0,16498229788305664,4,4,9,2,1,0] [0],.corner [1,72057594037927936,6,4,9,5,2,1,12,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,4,9,5,6,1,12,2,0,3,1,1,9,1,0,0] [0],.land 0 238 0 0,.corner [1,72057594037927936,7,4,9,5,2,1,7,12,2,1,4,1,1,5,1,0,0] [0]],[0,1,2,3,4,-7,-10907724782674804,-7,-11918947190333888,-6,-21243413869896056,-5,-9071785917429068]⟩
def localLedger : Ledger := fun key => if key = (0,238,0,0) then some [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(1768559438007110,3537118876014220),(-23117422743655867,-21757574346970227),(-9071785917429068,-8610882487532389),(-21243413869896056,-19037877553598949),(-11918947190333888,-10907724782674804),(-6799241983428197,-5439393586742557),(-1076360310941549,-538180155470775)] else (none)
end FifthStrict.CloudRoute.Crop.P0L238S0O0
namespace FifthStrict.CloudRoute.Crop.P0L238S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,55559364249622272,5,4,9,2,1,12,0,16498229788305664,4,4,9,2,1,0] [0],.corner [1,72057594037927936,7,4,9,2,5,6,1,12,2,0,4,1,1,9,1,0,0] [0],.land 0 238 1 0],[0,1,2,-7,-12454029589836972,-5,-9584122616798139]⟩
def localLedger : Ledger := fun key => if key = (0,238,1,0) then some [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-9584122616798139,-8610882487532389),(-19037877553598949,-16318180760227671),(-12454029589836972,-10763603109415486),(-6799241983428197,-5439393586742557),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P0L238S1O0
namespace FifthStrict.CloudRoute.Crop.P0L246S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10225422953944712,-9687242798473938),(-21757574346970227,-20397725950284588),(-15069044353181680,-12916323731298583),(-5779355685913967,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [4,56023650143261952,4,4,9,2,1,0,7853878227271936,5,4,9,2,1,12,0,4909553850991872,5,4,9,5,1,11,0,3270511816402176,5,4,9,5,6,1,0] [0],.corner [1,72057594037927936,6,4,8,5,6,1,11,2,0,3,1,1,8,1,0,0] [0],.corner [3,59295679540568320,4,4,9,2,1,0,554713746024960,5,4,9,2,1,11,0,12207200751334656,5,4,9,2,1,12,0] [0],.corner [1,72057594037927936,5,4,5,2,1,11,0] [0],.corner [1,72057594037927936,4,4,8,5,1,0] [0],.corner [4,50621535757644800,4,4,9,2,1,0,644387382788864,5,4,9,2,1,11,0,10635153279603456,5,4,9,2,1,12,0,10156517617890816,4,4,8,5,1,0] [0]],[0,1,2,2,2,2,3,-1,65731459112597592,-8,-5524384111535410,4,-5,-9956332876209325,5,-2,34486909041138646,-1,65436699206263074,-8,-5609374636328262,-7,-13992684042240132,-2,33602629322135091]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L246S0O0
namespace FifthStrict.CloudRoute.Crop.P0L246S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,5,6,1,11,1,3,0] [0],.land 0 246 1 0],[0,1,-7,-14066757087183300]⟩
def localLedger : Ledger := fun key => if key = (0,246,1,0) then some [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14066757087183300,-12916323731298583),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P0L246S1O0
namespace FifthStrict.CloudRoute.Crop.P0L246S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [2,34117242652699392,5,4,9,2,1,12,0,37940351385228544,6,6,1,11,4,9,5,0] [0],.corner [3,59295679540568320,4,4,9,2,1,0,554713746024960,5,4,9,2,1,11,0,12207200751334656,5,4,9,2,1,12,0] [0],.corner [1,72057594037927936,8,4,9,2,5,6,1,11,12,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,4,9,5,1,11,0] [0],.corner [1,72057594037927936,7,4,9,2,5,6,1,11,2,0,4,1,1,9,1,0,0] [0]],[0,1,1,2,1,3,-5,-10225422953944712,-7,-13992684042240132,-1,64847179393594037,-8,-5779355685913967,4,-6,-17678029156913310,-2,33602629322135091]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L246S2O0
namespace FifthStrict.CloudRoute.Crop.P0L246S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [3,21962519264336384,5,4,9,5,1,11,0,35278737500112896,5,4,9,2,1,12,0,14816337273478656,4,4,9,5,1,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L246S3O0
namespace FifthStrict.CloudRoute.Crop.P0L246S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [3,26683229847277824,5,4,8,5,1,11,0,35032862896285184,5,4,9,2,1,12,0,10341501294364928,4,4,8,5,1,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L246S4O0
namespace FifthStrict.CloudRoute.Crop.P0L246S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [2,34117242652699136,5,4,9,2,1,12,0,37940351385228800,5,4,9,5,1,11,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L246S5O0
namespace FifthStrict.CloudRoute.Crop.P0L246S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [3,59295679540568320,4,4,9,2,1,0,554713746024960,5,4,9,2,1,11,0,12207200751334656,5,4,9,2,1,12,0] [0],.land 0 246 6 0,.corner [1,72057594037927936,7,4,9,5,2,1,11,7,2,1,4,1,1,5,1,0,0] [0]],[0,1,2,-7,-11476231097172381,-5,-10705327971389192]⟩
def localLedger : Ledger := fun key => if key = (0,246,6,0) then some [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10705327971389192,-9687242798473938),(-21757574346970227,-19037877553598949),(-12916323731298583,-11476231097172381),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P0L246S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0000Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P0L206S0O0.localLedger,P0L206S0O0.packet,P0L206S0O0.box),(P0L206S1O0.localLedger,P0L206S1O0.packet,P0L206S1O0.box),(P0L206S2O0.localLedger,P0L206S2O0.packet,P0L206S2O0.box),(P0L208S0O0.localLedger,P0L208S0O0.packet,P0L208S0O0.box),(P0L208S1O0.localLedger,P0L208S1O0.packet,P0L208S1O0.box),(P0L208S2O0.localLedger,P0L208S2O0.packet,P0L208S2O0.box),(P0L208S3O0.localLedger,P0L208S3O0.packet,P0L208S3O0.box),(P0L238S0O0.localLedger,P0L238S0O0.packet,P0L238S0O0.box),(P0L238S1O0.localLedger,P0L238S1O0.packet,P0L238S1O0.box),(P0L246S0O0.localLedger,P0L246S0O0.packet,P0L246S0O0.box),(P0L246S1O0.localLedger,P0L246S1O0.packet,P0L246S1O0.box),(P0L246S2O0.localLedger,P0L246S2O0.packet,P0L246S2O0.box),(P0L246S3O0.localLedger,P0L246S3O0.packet,P0L246S3O0.box),(P0L246S4O0.localLedger,P0L246S4O0.packet,P0L246S4O0.box),(P0L246S5O0.localLedger,P0L246S5O0.packet,P0L246S5O0.box),(P0L246S6O0.localLedger,P0L246S6O0.packet,P0L246S6O0.box)]
private theorem batchOK_Part0000Block0000 : CropRoute.batchPackets batchRows_Part0000Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P0L206S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L206S0O0
namespace FifthStrict.CloudRoute.Crop.P0L206S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L206S1O0
namespace FifthStrict.CloudRoute.Crop.P0L206S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L206S2O0
namespace FifthStrict.CloudRoute.Crop.P0L208S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L208S0O0
namespace FifthStrict.CloudRoute.Crop.P0L208S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L208S1O0
namespace FifthStrict.CloudRoute.Crop.P0L208S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L208S2O0
namespace FifthStrict.CloudRoute.Crop.P0L208S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L208S3O0
namespace FifthStrict.CloudRoute.Crop.P0L238S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L238S0O0
namespace FifthStrict.CloudRoute.Crop.P0L238S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L238S1O0
namespace FifthStrict.CloudRoute.Crop.P0L246S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L246S0O0
namespace FifthStrict.CloudRoute.Crop.P0L246S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L246S1O0
namespace FifthStrict.CloudRoute.Crop.P0L246S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L246S2O0
namespace FifthStrict.CloudRoute.Crop.P0L246S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L246S3O0
namespace FifthStrict.CloudRoute.Crop.P0L246S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L246S4O0
namespace FifthStrict.CloudRoute.Crop.P0L246S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L246S5O0
namespace FifthStrict.CloudRoute.Crop.P0L246S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L246S6O0
