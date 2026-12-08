import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P880L12219S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(0,3537118876014220),(13598483966856391,14958332363542030),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,11,1,8,5,12,1,5,0] [0],.land 880 12219 8 0,.corner [1,72057594037927936,8,0,2,7,11,1,3,5,12,0] [0],.corner [1,72057594037927936,10,0,2,7,10,11,1,3,8,5,12,2,0,5,1,1,2,1,2,0,3,1,1,2,1,0,0,2,2,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,9,0,2,7,11,1,3,8,5,12,2,0,4,1,1,2,1,0,2,0,4,1,1,3,1,0,0] [0]],[0,0,1,2,-9,-3396600427444020,3,-7,-9420990709079733,4,-6,12939528438306617,-5,-8847725711071893,-4,14329165624511520]⟩
def localLedger : Ledger := fun key => if key = (880,12219,8,0) then some [(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(0,3537118876014220),(14329165624511520,14958332363542030),(-8847725711071893,-8610882487532389),(12238635570170752,12939528438306617),(-9687242798473938,-9420990709079733),(2719696793371278,4079545190056917),(-4305441243766195,-3396600427444020)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12219S8O0
namespace FifthStrict.CloudRoute.Crop.P880L12219S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,10,11,1,8,5,2,2,6,1,1,10,1,0,0] [0],.corner [1,72057594037927936,9,0,9,2,7,10,11,1,3,5,1,7,0] [0],.land 880 12219 20 0,.corner [1,72057594037927936,9,0,2,7,10,11,1,3,8,5,2,1,6,1,1,7,1,2,2,5,1,1,11,1,0,0,0] [0]],[0,0,1,2,-9,-4200565739099633,3,-7,-9421029620180514,3,-6,12939636524697674,-5,-8847774710235838,-4,14329035200266311]⟩
def localLedger : Ledger := fun key => if key = (880,12219,20,0) then some [(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(14329035200266311,14958332363542030),(-8847774710235838,-8610882487532389),(12238635570170752,12939636524697674),(-9687242798473938,-9421029620180514),(4079545190056917,5439393586742556),(-4200565739099633,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12219S20O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 880 12232 1 0,.corner [1,72057594037927936,7,0,2,7,10,11,1,12,0] [0]],[0,1,-9,-3153500443014203]⟩
def localLedger : Ledger := fun key => if key = (880,12232,1,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-3153500443014203)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12232S1O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,1,12,0] [0],.corner [1,72057594037927936,6,0,2,7,11,1,12,0] [0],.corner [1,72057594037927936,6,7,1,5,0,6,2,0] [0],.corner [1,72057594037927936,7,0,2,7,11,1,5,12,0] [0],.land 880 12232 2 0,.corner [2,8446696796833280,6,7,1,5,0,6,2,0,63610897241094656,5,0,2,7,1,12,0] [0],.corner [1,72057594037927936,6,0,2,7,1,8,12,0] [0],.corner [2,29772464663067136,6,0,2,7,1,8,12,0,42285129374860800,6,7,1,5,0,6,2,0] [0],.corner [2,9138800314372096,6,7,1,5,0,6,2,0,62918793723555840,5,0,2,7,1,12,0] [0],.corner [1,72057594037927936,8,0,9,2,7,11,1,5,12,2,0,4,1,1,9,1,0,0] [0],.corner [2,29638560350633984,6,0,2,7,1,8,12,0,42419033687293952,6,7,1,5,0,6,2,0] [10,0,0]],[0,1,2,2,2,3,0,-9,-3229080932824647,-4,11488686612589807,-2,346195509989891795,-5,-10494513031680099,2,2,2,3,0,-9,-3229080932824647,-4,11488686612589807,-2,346195509989891795,-5,-10494513031680099,-1,74279496396298625,-3,1768559438007110,-1,73100456770960552,2,4,0,-9,-4082023070571896,1,-8,3766950520065117,5,1,2,0,6,-7,-11180321543224048,0,6,-7,-11180321543224048,-1,73689976583629588,-2,346195509989891795,2,2,0,0,0,3,-7,-11284501151676189,-7,-11388680760128329,-1,74574256302633143,-2,346416579919642684,0,-9,-3229080932824647,7,-7,-11180321543224048,2,0,8,3,-7,-11284501151676189,-7,-11388680760128329,0,1,9,-3,2652839157010665,0,-6,12451993512445437,3,-7,-11284501151676189,-7,-11388680760128329,-1,75163776115302180,-2,346416579919642684,0,-9,-3229080932824647,10,-7,-11180321543224048,-1,74869016208967662,-2,346195509989891795,-1,74279496396298625,-3,1768559438007110,-1,73100456770960552,-7,-11597039977032609,1,1,0,2,0,0,6,-7,-11301783264886261,-1,74869016208967662,-2,346195509989891795,-1,74279496396298625,-3,1768559438007110,-1,73100456770960552,-6,12665351454720122,-5,-10281408101632480,-4,12098586051694501]⟩
def localLedger : Ledger := fun key => if key = (880,12232,2,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12098586051694501,12238635570170752),(-10281408101632480,-10225422953944712),(12238635570170752,12665351454720122),(-11839963420357035,-11597039977032609),(2719696793371278,3766950520065117),(-4305441243766195,-4082023070571896)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12232S2O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 880 12232 3 0,.corner [1,72057594037927936,5,0,2,7,1,12,0] [0]],[0,1,-9,-2370730872644848]⟩
def localLedger : Ledger := fun key => if key = (880,12232,3,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2370730872644848)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12232S3O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 880 12232 4 0,.corner [1,72057594037927936,7,0,2,7,10,11,1,12,0] [0]],[0,1,-9,-2389225174730622]⟩
def localLedger : Ledger := fun key => if key = (880,12232,4,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2389225174730622)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12232S4O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 880 12232 5 0,.corner [1,72057594037927936,5,0,2,7,1,12,0] [0]],[0,1,-9,-3072932126544455]⟩
def localLedger : Ledger := fun key => if key = (880,12232,5,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3072932126544455)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12232S5O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 880 12232 6 0,.corner [1,72057594037927936,6,0,2,7,11,1,12,0] [0]],[0,1,-9,-3213897677184913]⟩
def localLedger : Ledger := fun key => if key = (880,12232,6,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-3213897677184913)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12232S6O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,7,1,4,1,1,0] [0],.land 880 12232 27 0],[0,1,-9,-4304650051383658]⟩
def localLedger : Ledger := fun key => if key = (880,12232,27,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4304650051383658,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12232S27O0
namespace FifthStrict.CloudRoute.Crop.P880L12233S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 880 12233 2 0,.corner [1,72057594037927936,5,0,2,7,1,12,0] [0]],[0,1,-9,-2550327940600920]⟩
def localLedger : Ledger := fun key => if key = (880,12233,2,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2550327940600920)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12233S2O0
namespace FifthStrict.CloudRoute.Crop.P880L12233S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 880 12233 3 0,.corner [1,72057594037927936,6,0,2,7,11,1,12,0] [0]],[0,1,-9,-2536657894435984]⟩
def localLedger : Ledger := fun key => if key = (880,12233,3,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2536657894435984)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12233S3O0
namespace FifthStrict.CloudRoute.Crop.P880L12251S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,7,1,8,5,0,6,2,0] [0],.land 880 12251 2 0],[0,1,-5,-9612761186972574]⟩
def localLedger : Ledger := fun key => if key = (880,12251,2,0) then some [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-9612761186972574,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12251S2O0
namespace FifthStrict.CloudRoute.Crop.P880L12279S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 880 12279 1 0,.corner [1,72057594037927936,6,0,2,7,1,3,12,0] [0]],[0,1,-9,-2202264541239814]⟩
def localLedger : Ledger := fun key => if key = (880,12279,1,0) then some [(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2202264541239814)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12279S1O0
namespace FifthStrict.CloudRoute.Crop.P880L12279S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(0,3537118876014220),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 880 12279 2 0,.corner [1,72057594037927936,7,0,2,7,11,1,3,12,0] [0]],[0,1,-9,-2648167021209678]⟩
def localLedger : Ledger := fun key => if key = (880,12279,2,0) then some [(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(0,3537118876014220),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2648167021209678)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12279S2O0
namespace FifthStrict.CloudRoute.Crop.P880L12279S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,3,5,0] [0],.land 880 12279 11 0],[0,1,-9,-3974608976867379]⟩
def localLedger : Ledger := fun key => if key = (880,12279,11,0) then some [(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-3974608976867379,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12279S11O0
namespace FifthStrict.CloudRoute.Crop.P880L12286S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-9149062643003164,-8879972565267777),(10878787173485113,12238635570170752),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 880 12286 0 0,.corner [1,72057594037927936,9,0,6,2,7,10,11,1,3,12,1,7,0] [0]],[0,1,-9,-2682068678052642]⟩
def localLedger : Ledger := fun key => if key = (880,12286,0,0) then some [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-9149062643003164,-8879972565267777),(10878787173485113,12238635570170752),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2682068678052642)] else (none)
end FifthStrict.CloudRoute.Crop.P880L12286S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0880Block0018 : List (Ledger × CropRoute.Packet × Box) := [(P880L12219S8O0.localLedger,P880L12219S8O0.packet,P880L12219S8O0.box),(P880L12219S20O0.localLedger,P880L12219S20O0.packet,P880L12219S20O0.box),(P880L12232S1O0.localLedger,P880L12232S1O0.packet,P880L12232S1O0.box),(P880L12232S2O0.localLedger,P880L12232S2O0.packet,P880L12232S2O0.box),(P880L12232S3O0.localLedger,P880L12232S3O0.packet,P880L12232S3O0.box),(P880L12232S4O0.localLedger,P880L12232S4O0.packet,P880L12232S4O0.box),(P880L12232S5O0.localLedger,P880L12232S5O0.packet,P880L12232S5O0.box),(P880L12232S6O0.localLedger,P880L12232S6O0.packet,P880L12232S6O0.box),(P880L12232S27O0.localLedger,P880L12232S27O0.packet,P880L12232S27O0.box),(P880L12233S2O0.localLedger,P880L12233S2O0.packet,P880L12233S2O0.box),(P880L12233S3O0.localLedger,P880L12233S3O0.packet,P880L12233S3O0.box),(P880L12251S2O0.localLedger,P880L12251S2O0.packet,P880L12251S2O0.box),(P880L12279S1O0.localLedger,P880L12279S1O0.packet,P880L12279S1O0.box),(P880L12279S2O0.localLedger,P880L12279S2O0.packet,P880L12279S2O0.box),(P880L12279S11O0.localLedger,P880L12279S11O0.packet,P880L12279S11O0.box),(P880L12286S0O0.localLedger,P880L12286S0O0.packet,P880L12286S0O0.box)]
private theorem batchOK_Part0880Block0018 : CropRoute.batchPackets batchRows_Part0880Block0018 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P880L12219S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12219S8O0
namespace FifthStrict.CloudRoute.Crop.P880L12219S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12219S20O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12232S1O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12232S2O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12232S3O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12232S4O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12232S5O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12232S6O0
namespace FifthStrict.CloudRoute.Crop.P880L12232S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12232S27O0
namespace FifthStrict.CloudRoute.Crop.P880L12233S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12233S2O0
namespace FifthStrict.CloudRoute.Crop.P880L12233S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12233S3O0
namespace FifthStrict.CloudRoute.Crop.P880L12251S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12251S2O0
namespace FifthStrict.CloudRoute.Crop.P880L12279S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12279S1O0
namespace FifthStrict.CloudRoute.Crop.P880L12279S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12279S2O0
namespace FifthStrict.CloudRoute.Crop.P880L12279S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12279S11O0
namespace FifthStrict.CloudRoute.Crop.P880L12286S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0880Block0018 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0880Block0018 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P880L12286S0O0
