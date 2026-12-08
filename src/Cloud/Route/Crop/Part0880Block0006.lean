import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P880L10293S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(11558711371827932,11898673470999342),(-10225422953944712,-9687242798473938),(4079545190056917,4759469388399736),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,1,4,5,0,6,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P880L10293S1O0
namespace FifthStrict.CloudRoute.Crop.P880L10293S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(11558711371827932,11898673470999342),(-10225422953944712,-9687242798473938),(4079545190056917,4759469388399736),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,10,1,12,0] [0],.land 880 10293 2 0,.corner [1,72057594037927936,5,0,6,2,1,12,0] [0]],[0,1,2,-9,-2688014870712652,-7,-11469828779942112]⟩
def localLedger : Ledger := fun key => if key = (880,10293,2,0) then some [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(11558711371827932,11898673470999342),(-10225422953944712,-9687242798473938),(4079545190056917,4759469388399736),(-11469828779942112,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2688014870712652)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10293S2O0
namespace FifthStrict.CloudRoute.Crop.P880L10293S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(11558711371827932,11898673470999342),(-10225422953944712,-9687242798473938),(4079545190056917,4759469388399736),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,38795732359142656,6,0,6,2,10,11,12,0,33261861678785280,6,6,2,1,8,5,0,0] [0],.corner [3,15514864897533184,6,6,2,1,8,5,0,0,9976342657102592,6,6,2,1,8,4,0,0,46566386483292160,6,2,1,4,5,0,6,0] [0],.corner [1,72057594037927936,6,0,6,2,10,11,12,0] [0],.land 880 10293 5 0,.corner [1,72057594037927936,7,0,6,2,10,1,11,12,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,0,6,2,10,11,8,12,1,1,0] [0],.corner [1,72057594037927936,7,0,6,2,10,11,1,12,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,0,6,2,10,11,4,12,0] [0]],[0,1,2,3,4,-9,-2904537132157520,2,-8,4454183249955226,5,-7,-11227535119989578,-7,-11422665643492407,-6,4456700221714970,6,7,-3,6189958033024885,6,7,-3,6189958033024885,-2,347521929568397128,-5,-9935323403803655,-5,-10070863738188999,1,-4,11884775317513281]⟩
def localLedger : Ledger := fun key => if key = (880,10293,5,0) then some [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(11558711371827932,11884775317513281),(-10070863738188999,-9935323403803655),(4456700221714970,4759469388399736),(-11422665643492407,-11227535119989578),(4079545190056917,4454183249955226),(-3229080932824647,-2904537132157520)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10293S5O0
namespace FifthStrict.CloudRoute.Crop.P880L10296S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(11558711371827932,11898673470999342),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,1,12,0] [0],.corner [1,72057594037927936,6,0,6,2,1,3,12,1,1,0] [0],.land 880 10296 2 0],[0,1,2,1,-9,-2719333983385297,-7,-12502539482719245,-5,-10303686868557126]⟩
def localLedger : Ledger := fun key => if key = (880,10296,2,0) then some [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(11558711371827932,11898673470999342),(-10303686868557126,-9687242798473938),(4079545190056917,4759469388399736),(-12502539482719245,-11839963420357035),(1359848396685639,2719696793371278),(-3229080932824647,-2719333983385297)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10296S2O0
namespace FifthStrict.CloudRoute.Crop.P880L10296S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(11558711371827932,11898673470999342),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 880 10296 8 0,.corner [1,72057594037927936,6,0,6,2,10,11,12,0] [0]],[0,1,-9,-2297217715207353]⟩
def localLedger : Ledger := fun key => if key = (880,10296,8,0) then some [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(11558711371827932,11898673470999342),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2297217715207353)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10296S8O0
namespace FifthStrict.CloudRoute.Crop.P880L10322S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(12238635570170752,12578597669342161),(-11301783264886261,-10763603109415486),(5269412537156851,5439393586742556),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [4,24038639589600256,5,0,6,2,1,5,0,12362735733291264,5,0,6,2,1,8,0,8354175281409024,6,6,2,1,8,5,0,0,27302043433627392,5,0,6,2,1,4,0] [0],.corner [1,72057594037927936,5,0,9,6,2,1,0] [0],.land 880 10322 0 0],[0,1,1,1,2,-9,-3986021458611106,-8,1770487511429206,-7,-12399209613444797,-5,-11111173634833372]⟩
def localLedger : Ledger := fun key => if key = (880,10322,0,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(12238635570170752,12578597669342161),(-11111173634833372,-10763603109415486),(5269412537156851,5439393586742556),(-12399209613444797,-11839963420357035),(1770487511429206,2719696793371278),(-3986021458611106,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10322S0O0
namespace FifthStrict.CloudRoute.Crop.P880L10322S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-11301783264886261,-10763603109415486),(4759469388399736,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,6,2,1,0] [0],.land 880 10322 2 0],[0,1,-7,-12537984613226502]⟩
def localLedger : Ledger := fun key => if key = (880,10322,2,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-11301783264886261,-10763603109415486),(4759469388399736,5439393586742556),(-12537984613226502,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10322S2O0
namespace FifthStrict.CloudRoute.Crop.P880L10322S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-11301783264886261,-10763603109415486),(4759469388399736,5439393586742556),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,10,1,11,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,6,0,9,6,2,10,1,1,3,0] [0],.land 880 10322 4 0,.corner [1,72057594037927936,5,0,6,2,10,11,0] [0]],[0,1,2,-9,-3891064681763865,3,-8,5060168880839750,-7,-12538001186473131]⟩
def localLedger : Ledger := fun key => if key = (880,10322,4,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-11301783264886261,-10763603109415486),(4759469388399736,5439393586742556),(-12538001186473131,-11839963420357035),(4079545190056917,5060168880839750),(-3891064681763865,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10322S4O0
namespace FifthStrict.CloudRoute.Crop.P880L10331S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(12238635570170752,12408616619756456),(-10225422953944712,-9687242798473938),(5269412537156851,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,10,1,12,0] [0],.land 880 10331 0 0,.corner [1,72057594037927936,7,0,6,2,10,1,8,12,0] [0],.corner [1,72057594037927936,7,0,6,2,10,1,4,12,0] [0]],[0,1,0,-9,-2643739082056047,2,-8,3431466935471153,-7,-11296229786113757,3,-5,-9810298434116267]⟩
def localLedger : Ledger := fun key => if key = (880,10331,0,0) then some [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(12238635570170752,12408616619756456),(-10225422953944712,-9810298434116267),(5269412537156851,5439393586742556),(-11296229786113757,-10763603109415486),(2719696793371278,3431466935471153),(-3229080932824647,-2643739082056047)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10331S0O0
namespace FifthStrict.CloudRoute.Crop.P880L10333S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(5099431487571146,5439393586742556),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,10,11,1,12,2,0,3,1,1,6,1,0,0] [0],.land 880 10333 6 0,.corner [1,72057594037927936,6,0,6,2,10,11,12,0] [0],.corner [1,72057594037927936,7,0,6,2,10,11,1,12,1,3,0] [0],.corner [1,72057594037927936,8,0,6,2,10,11,1,8,12,2,2,6,1,1,10,1,0,0] [0]],[0,1,2,-9,-2478040482838011,3,-8,5386882335663358,4,-7,-10807720371365206,-7,-11722048373473369]⟩
def localLedger : Ledger := fun key => if key = (880,10333,6,0) then some [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(5099431487571146,5439393586742556),(-11722048373473369,-10807720371365206),(4079545190056917,5386882335663358),(-3229080932824647,-2478040482838011)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10333S6O0
namespace FifthStrict.CloudRoute.Crop.P880L10495S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,6,2,7,1,8,4,5,0,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,1,8,12,0] [0],.corner [1,72057594037927936,7,0,2,7,1,8,4,12,1,1,0] [0]],[0,0,0,1,0,-5,-8072702332061615,-1,74869016208967662,0,-2,351059048444411348,1,-9,-2152720621883098,-1,74279496396298625,0,-2,351943328163414903,-1,73100456770960552,2,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P880L10495S20O0
namespace FifthStrict.CloudRoute.Crop.P880L10495S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,10,11,1,8,12,2,2,6,1,1,10,1,0,0] [0],.corner [1,72057594037927936,9,0,2,7,10,1,11,8,4,12,2,1,6,1,1,7,1,2,2,5,1,1,1,1,0,0,0] [0]],[0,1,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P880L10495S21O0
namespace FifthStrict.CloudRoute.Crop.P880L10525S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 880 10525 3 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,3,12,1,1,0] [0]],[0,1,-9,-72094343410887]⟩
def localLedger : Ledger := fun key => if key = (880,10525,3,0) then some [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-72094343410887)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10525S3O0
namespace FifthStrict.CloudRoute.Crop.P880L10525S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 880 10525 4 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,3,12,1,3,0] [0]],[0,1,-9,-72008594873982]⟩
def localLedger : Ledger := fun key => if key = (880,10525,4,0) then some [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-72008594873982)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10525S4O0
namespace FifthStrict.CloudRoute.Crop.P880L10525S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 880 10525 10 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,3,12,1,3,0] [0]],[0,1,-9,-71923566913017]⟩
def localLedger : Ledger := fun key => if key = (880,10525,10,0) then some [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-71923566913017)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10525S10O0
namespace FifthStrict.CloudRoute.Crop.P880L10525S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 880 10525 21 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,4,0] [0]],[0,1,-9,-227168770963971]⟩
def localLedger : Ledger := fun key => if key = (880,10525,21,0) then some [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-227168770963971)] else (none)
end FifthStrict.CloudRoute.Crop.P880L10525S21O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0880Block0006 : List (Ledger × CropRoute.Packet × Box) := [(P880L10293S1O0.localLedger,P880L10293S1O0.packet,P880L10293S1O0.box),(P880L10293S2O0.localLedger,P880L10293S2O0.packet,P880L10293S2O0.box),(P880L10293S5O0.localLedger,P880L10293S5O0.packet,P880L10293S5O0.box),(P880L10296S2O0.localLedger,P880L10296S2O0.packet,P880L10296S2O0.box),(P880L10296S8O0.localLedger,P880L10296S8O0.packet,P880L10296S8O0.box),(P880L10322S0O0.localLedger,P880L10322S0O0.packet,P880L10322S0O0.box),(P880L10322S2O0.localLedger,P880L10322S2O0.packet,P880L10322S2O0.box),(P880L10322S4O0.localLedger,P880L10322S4O0.packet,P880L10322S4O0.box),(P880L10331S0O0.localLedger,P880L10331S0O0.packet,P880L10331S0O0.box),(P880L10333S6O0.localLedger,P880L10333S6O0.packet,P880L10333S6O0.box),(P880L10495S20O0.localLedger,P880L10495S20O0.packet,P880L10495S20O0.box),(P880L10495S21O0.localLedger,P880L10495S21O0.packet,P880L10495S21O0.box),(P880L10525S3O0.localLedger,P880L10525S3O0.packet,P880L10525S3O0.box),(P880L10525S4O0.localLedger,P880L10525S4O0.packet,P880L10525S4O0.box),(P880L10525S10O0.localLedger,P880L10525S10O0.packet,P880L10525S10O0.box),(P880L10525S21O0.localLedger,P880L10525S21O0.packet,P880L10525S21O0.box)]
private theorem batchOK_Part0880Block0006 : CropRoute.batchPackets batchRows_Part0880Block0006 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P880L10293S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10293S1O0
namespace FifthStrict.CloudRoute.Crop.P880L10293S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10293S2O0
namespace FifthStrict.CloudRoute.Crop.P880L10293S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10293S5O0
namespace FifthStrict.CloudRoute.Crop.P880L10296S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10296S2O0
namespace FifthStrict.CloudRoute.Crop.P880L10296S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10296S8O0
namespace FifthStrict.CloudRoute.Crop.P880L10322S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10322S0O0
namespace FifthStrict.CloudRoute.Crop.P880L10322S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10322S2O0
namespace FifthStrict.CloudRoute.Crop.P880L10322S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10322S4O0
namespace FifthStrict.CloudRoute.Crop.P880L10331S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10331S0O0
namespace FifthStrict.CloudRoute.Crop.P880L10333S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10333S6O0
namespace FifthStrict.CloudRoute.Crop.P880L10495S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10495S20O0
namespace FifthStrict.CloudRoute.Crop.P880L10495S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10495S21O0
namespace FifthStrict.CloudRoute.Crop.P880L10525S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10525S3O0
namespace FifthStrict.CloudRoute.Crop.P880L10525S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10525S4O0
namespace FifthStrict.CloudRoute.Crop.P880L10525S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10525S10O0
namespace FifthStrict.CloudRoute.Crop.P880L10525S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0006 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0006 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L10525S21O0
