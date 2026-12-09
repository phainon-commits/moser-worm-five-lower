import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0484
def c16138 : Cut := ⟨16138,[(71921417145622478,73100456770960552),(345974440060140906,346195509989891795),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-9956332876209325,-9687242798473938),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f16138 : AnnotatedLeaf := [⟨⟨766906090274999,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13248790539411763,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35337000558076060,[6, 2, 7, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22704896850165112,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t16138 : CornerProof.Search := .done
def c16164 : Cut := ⟨16164,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-6799241983428197,-6119317785085377),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f16164 : AnnotatedLeaf := [⟨⟨3705133394709022,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5275197105405031,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1321481512205611,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨61755782025608270,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t16164 : CornerProof.Search := .done
def c16174 : Cut := ⟨16174,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-7534522176590841,-7265432098855454),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16174 : AnnotatedLeaf := [⟨⟨18333389642343530,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19381381960424249,[0, 9, 6, 2, 1, 11, 3, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨8898004915016177,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25444817520143978,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩]
def t16174 : CornerProof.Search := .done
def c16175 : Cut := ⟨16175,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-7265432098855454,-6996342021120067),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16175 : AnnotatedLeaf := [⟨⟨18333389642343530,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19381381960424249,[0, 9, 6, 2, 1, 11, 3, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨8898004915016177,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25444817520143978,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩]
def t16175 : CornerProof.Search := .done
def c16176 : Cut := ⟨16176,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-7534522176590841,-7265432098855454),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16176 : AnnotatedLeaf := [⟨⟨18333389642343530,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19381381960424249,[0, 9, 6, 2, 1, 11, 3, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨8898004915016177,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25444817520143978,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩]
def t16176 : CornerProof.Search := .done
def c16183 : Cut := ⟨16183,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16183 : AnnotatedLeaf := [⟨⟨11694157472894672,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10062432639398590,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨30574871289001406,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19726132636633267,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t16183 : CornerProof.Search := .done
def c16205 : Cut := ⟨16205,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-10878787173485114,-9518938776799475),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16205 : AnnotatedLeaf := [⟨⟨19317070053277928,[2, 10, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨21030586526731256,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨20855852337391694,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨10854085120527056,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t16205 : CornerProof.Search := .done
def c16206 : Cut := ⟨16206,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-10878787173485114,-9518938776799475),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16206 : AnnotatedLeaf := [⟨⟨21921714030277132,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3558020243170064,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3082995975275172,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨43494863789205566,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16206 : CornerProof.Search := .done
def c16207 : Cut := ⟨16207,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16207 : AnnotatedLeaf := [⟨⟨21921714030277132,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3558020243170064,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3082995975275172,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨43494863789205566,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16207 : CornerProof.Search := .done
def c16208 : Cut := ⟨16208,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f16208 : AnnotatedLeaf := [⟨⟨21921714030277132,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨3558020243170064,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨3082995975275172,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨43494863789205566,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16208 : CornerProof.Search := .done
def c16211 : Cut := ⟨16211,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8879972565267777,-8610882487532389),(-2719696793371279,-2039772595028460),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16211 : AnnotatedLeaf := [⟨⟨26758670412217682,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18498415637645427,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26264429968784920,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨536078019279905,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16211 : CornerProof.Search := .done
def c16212 : Cut := ⟨16212,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8879972565267777,-8610882487532389),(-1359848396685640,-679924198342820),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16212 : AnnotatedLeaf := [⟨⟨26758670412217682,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18498415637645427,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26264429968784920,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨536078019279905,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16212 : CornerProof.Search := .done
def c16221 : Cut := ⟨16221,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16221 : AnnotatedLeaf := [⟨⟨1850168510685971,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨16749808414645837,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33762256527381569,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨19695360585214558,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t16221 : CornerProof.Search := .done
def c16247 : Cut := ⟨16247,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16247 : AnnotatedLeaf := [⟨⟨26758670412217682,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18498415637645427,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26264429968784920,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨536078019279905,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16247 : CornerProof.Search := .done
def c16248 : Cut := ⟨16248,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16248 : AnnotatedLeaf := [⟨⟨26758670412217682,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18498415637645427,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26264429968784920,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨536078019279905,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16248 : CornerProof.Search := .done
def c16278 : Cut := ⟨16278,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16278 : AnnotatedLeaf := [⟨⟨961284981781323,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20483194075062522,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3072497186906842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47540617794177246,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t16278 : CornerProof.Search := .done
def c16280 : Cut := ⟨16280,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16280 : AnnotatedLeaf := [⟨⟨961284981781323,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20483194075062522,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3072497186906842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47540617794177246,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t16280 : CornerProof.Search := .done
def c16284 : Cut := ⟨16284,[(66026219018932111,70742377520284405),(348406209287400683,350174768725407793),(7074237752028440,7958517471031995),(0,1359848396685639),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16284 : AnnotatedLeaf := [⟨⟨961284981781323,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20483194075062522,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3072497186906842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47540617794177246,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t16284 : CornerProof.Search := .done
def cuts : List Cut := [c16138,c16164,c16174,c16175,c16176,c16183,c16205,c16206,c16207,c16208,c16211,c16212,c16221,c16247,c16248,c16278,c16280,c16284]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16138,t16138,c16138.box),(f16164,t16164,c16164.box),(f16174,t16174,c16174.box),(f16175,t16175,c16175.box),(f16176,t16176,c16176.box),(f16183,t16183,c16183.box),(f16205,t16205,c16205.box),(f16206,t16206,c16206.box),(f16207,t16207,c16207.box),(f16208,t16208,c16208.box),(f16211,t16211,c16211.box),(f16212,t16212,c16212.box),(f16221,t16221,c16221.box),(f16247,t16247,c16247.box),(f16248,t16248,c16248.box),(f16278,t16278,c16278.box),(f16280,t16280,c16280.box),(f16284,t16284,c16284.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16138 : FifthStrict.CornerKernel.rawCheck f16138 t16138 c16138.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16138 : StrictCut c16138 := physical c16138 f16138 t16138 check16138
theorem check16164 : FifthStrict.CornerKernel.rawCheck f16164 t16164 c16164.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16164 : StrictCut c16164 := physical c16164 f16164 t16164 check16164
theorem check16174 : FifthStrict.CornerKernel.rawCheck f16174 t16174 c16174.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16174 : StrictCut c16174 := physical c16174 f16174 t16174 check16174
theorem check16175 : FifthStrict.CornerKernel.rawCheck f16175 t16175 c16175.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16175 : StrictCut c16175 := physical c16175 f16175 t16175 check16175
theorem check16176 : FifthStrict.CornerKernel.rawCheck f16176 t16176 c16176.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16176 : StrictCut c16176 := physical c16176 f16176 t16176 check16176
theorem check16183 : FifthStrict.CornerKernel.rawCheck f16183 t16183 c16183.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16183 : StrictCut c16183 := physical c16183 f16183 t16183 check16183
theorem check16205 : FifthStrict.CornerKernel.rawCheck f16205 t16205 c16205.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16205 : StrictCut c16205 := physical c16205 f16205 t16205 check16205
theorem check16206 : FifthStrict.CornerKernel.rawCheck f16206 t16206 c16206.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16206 : StrictCut c16206 := physical c16206 f16206 t16206 check16206
theorem check16207 : FifthStrict.CornerKernel.rawCheck f16207 t16207 c16207.box = true := check_of_batch batchCheckOK 8 rfl
theorem area16207 : StrictCut c16207 := physical c16207 f16207 t16207 check16207
theorem check16208 : FifthStrict.CornerKernel.rawCheck f16208 t16208 c16208.box = true := check_of_batch batchCheckOK 9 rfl
theorem area16208 : StrictCut c16208 := physical c16208 f16208 t16208 check16208
theorem check16211 : FifthStrict.CornerKernel.rawCheck f16211 t16211 c16211.box = true := check_of_batch batchCheckOK 10 rfl
theorem area16211 : StrictCut c16211 := physical c16211 f16211 t16211 check16211
theorem check16212 : FifthStrict.CornerKernel.rawCheck f16212 t16212 c16212.box = true := check_of_batch batchCheckOK 11 rfl
theorem area16212 : StrictCut c16212 := physical c16212 f16212 t16212 check16212
theorem check16221 : FifthStrict.CornerKernel.rawCheck f16221 t16221 c16221.box = true := check_of_batch batchCheckOK 12 rfl
theorem area16221 : StrictCut c16221 := physical c16221 f16221 t16221 check16221
theorem check16247 : FifthStrict.CornerKernel.rawCheck f16247 t16247 c16247.box = true := check_of_batch batchCheckOK 13 rfl
theorem area16247 : StrictCut c16247 := physical c16247 f16247 t16247 check16247
theorem check16248 : FifthStrict.CornerKernel.rawCheck f16248 t16248 c16248.box = true := check_of_batch batchCheckOK 14 rfl
theorem area16248 : StrictCut c16248 := physical c16248 f16248 t16248 check16248
theorem check16278 : FifthStrict.CornerKernel.rawCheck f16278 t16278 c16278.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16278 : StrictCut c16278 := physical c16278 f16278 t16278 check16278
theorem check16280 : FifthStrict.CornerKernel.rawCheck f16280 t16280 c16280.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16280 : StrictCut c16280 := physical c16280 f16280 t16280 check16280
theorem check16284 : FifthStrict.CornerKernel.rawCheck f16284 t16284 c16284.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16284 : StrictCut c16284 := physical c16284 f16284 t16284 check16284
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16138
  · exact area16164
  · exact area16174
  · exact area16175
  · exact area16176
  · exact area16183
  · exact area16205
  · exact area16206
  · exact area16207
  · exact area16208
  · exact area16211
  · exact area16212
  · exact area16221
  · exact area16247
  · exact area16248
  · exact area16278
  · exact area16280
  · exact area16284
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0484
