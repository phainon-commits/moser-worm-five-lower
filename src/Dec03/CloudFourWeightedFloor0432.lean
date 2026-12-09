import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0432
def c6052 : Cut := ⟨6052,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6272692824355069,-5381801554707744),(-9858900875970885,-9518938776799475),(-6996342021120067,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f6052 : AnnotatedLeaf := [⟨⟨14785200627182214,[12, 9, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨540814581108800,[12, 9, 6, 2, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨10287764013772188,[9, 6, 2, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨46443814815864731,[9, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def t6052 : CornerProof.Search := .done
def c6054 : Cut := ⟨6054,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f6054 : AnnotatedLeaf := [⟨⟨22538815575770037,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18031095767230046,[2, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16574380671138394,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14913302023789457,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t6054 : CornerProof.Search := .done
def c6056 : Cut := ⟨6056,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f6056 : AnnotatedLeaf := [⟨⟨21224524454797646,[2, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨224974040539790,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15676848846178060,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34931246696412439,[6, 2, 7, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩]
def t6056 : CornerProof.Search := .done
def c6060 : Cut := ⟨6060,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f6060 : AnnotatedLeaf := [⟨⟨27597462239935735,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨3671649307918374,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36761821557231645,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4026660932842180,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6060 : CornerProof.Search := .done
def c6065 : Cut := ⟨6065,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f6065 : AnnotatedLeaf := [⟨⟨32812672441080233,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7062455721278537,[9, 6, 2, 7, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9850976449309176,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22331489426259988,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6065 : CornerProof.Search := .done
def c6073 : Cut := ⟨6073,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f6073 : AnnotatedLeaf := [⟨⟨15545747620004525,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14036749264570207,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22179305805416701,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨20295791347936501,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩]
def t6073 : CornerProof.Search := .done
def c6074 : Cut := ⟨6074,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f6074 : AnnotatedLeaf := [⟨⟨15545747620004525,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14036749264570207,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22179305805416701,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨20295791347936501,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩]
def t6074 : CornerProof.Search := .done
def c6087 : Cut := ⟨6087,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6087 : AnnotatedLeaf := [⟨⟨4406488688749491,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨28037475596860067,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25423041113320146,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14190588638998231,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6087 : CornerProof.Search := .done
def c6100 : Cut := ⟨6100,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6100 : AnnotatedLeaf := [⟨⟨13501320426191738,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨24670198502906623,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5791178688778126,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28094896420051447,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6100 : CornerProof.Search := .done
def c6132 : Cut := ⟨6132,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6132 : AnnotatedLeaf := [⟨⟨22622573499017300,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨113821022506985,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7942367790615173,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41378831725788476,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6132 : CornerProof.Search := .done
def c6138 : Cut := ⟨6138,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f6138 : AnnotatedLeaf := [⟨⟨372993237228001,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23877741221364432,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨40066792323117938,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7740067256217563,[0, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t6138 : CornerProof.Search := .done
def c6147 : Cut := ⟨6147,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,7958517471031995),(0,2719696793371278),(-8879972565267777,-8610882487532389),(-2719696793371279,0),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2421810699618486,-2152720621883098)]⟩
def f6147 : AnnotatedLeaf := [⟨⟨15398675564103070,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38220749758208985,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9558893091397639,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨8879275624218240,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t6147 : CornerProof.Search := .done
def c6157 : Cut := ⟨6157,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6157 : AnnotatedLeaf := [⟨⟨2325931009106805,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20790913003982544,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14960330844883875,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨33980419179954710,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t6157 : CornerProof.Search := .done
def c6159 : Cut := ⟨6159,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6159 : AnnotatedLeaf := [⟨⟨2325931009106805,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20790913003982544,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14960330844883875,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33980419179954710,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6159 : CornerProof.Search := .done
def c6163 : Cut := ⟨6163,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6163 : AnnotatedLeaf := [⟨⟨2325931009106805,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20790913003982544,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14960330844883875,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33980419179954710,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6163 : CornerProof.Search := .done
def c6165 : Cut := ⟨6165,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6165 : AnnotatedLeaf := [⟨⟨8014760892753310,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25589818270605742,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15901421109475317,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22551593765093565,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6165 : CornerProof.Search := .done
def c6167 : Cut := ⟨6167,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6167 : AnnotatedLeaf := [⟨⟨8014760892753310,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25589818270605742,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15901421109475317,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22551593765093565,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6167 : CornerProof.Search := .done
def c6173 : Cut := ⟨6173,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,2719696793371278),(-11986963073922229,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6173 : AnnotatedLeaf := [⟨⟨24738125611539109,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11506846135093681,[2, 7, 10, 1, 0, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨256266852415585,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨35556355438879559,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t6173 : CornerProof.Search := .done
def cuts : List Cut := [c6052,c6054,c6056,c6060,c6065,c6073,c6074,c6087,c6100,c6132,c6138,c6147,c6157,c6159,c6163,c6165,c6167,c6173]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6052,t6052,c6052.box),(f6054,t6054,c6054.box),(f6056,t6056,c6056.box),(f6060,t6060,c6060.box),(f6065,t6065,c6065.box),(f6073,t6073,c6073.box),(f6074,t6074,c6074.box),(f6087,t6087,c6087.box),(f6100,t6100,c6100.box),(f6132,t6132,c6132.box),(f6138,t6138,c6138.box),(f6147,t6147,c6147.box),(f6157,t6157,c6157.box),(f6159,t6159,c6159.box),(f6163,t6163,c6163.box),(f6165,t6165,c6165.box),(f6167,t6167,c6167.box),(f6173,t6173,c6173.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6052 : FifthStrict.CornerKernel.rawCheck f6052 t6052 c6052.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6052 : StrictCut c6052 := physical c6052 f6052 t6052 check6052
theorem check6054 : FifthStrict.CornerKernel.rawCheck f6054 t6054 c6054.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6054 : StrictCut c6054 := physical c6054 f6054 t6054 check6054
theorem check6056 : FifthStrict.CornerKernel.rawCheck f6056 t6056 c6056.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6056 : StrictCut c6056 := physical c6056 f6056 t6056 check6056
theorem check6060 : FifthStrict.CornerKernel.rawCheck f6060 t6060 c6060.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6060 : StrictCut c6060 := physical c6060 f6060 t6060 check6060
theorem check6065 : FifthStrict.CornerKernel.rawCheck f6065 t6065 c6065.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6065 : StrictCut c6065 := physical c6065 f6065 t6065 check6065
theorem check6073 : FifthStrict.CornerKernel.rawCheck f6073 t6073 c6073.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6073 : StrictCut c6073 := physical c6073 f6073 t6073 check6073
theorem check6074 : FifthStrict.CornerKernel.rawCheck f6074 t6074 c6074.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6074 : StrictCut c6074 := physical c6074 f6074 t6074 check6074
theorem check6087 : FifthStrict.CornerKernel.rawCheck f6087 t6087 c6087.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6087 : StrictCut c6087 := physical c6087 f6087 t6087 check6087
theorem check6100 : FifthStrict.CornerKernel.rawCheck f6100 t6100 c6100.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6100 : StrictCut c6100 := physical c6100 f6100 t6100 check6100
theorem check6132 : FifthStrict.CornerKernel.rawCheck f6132 t6132 c6132.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6132 : StrictCut c6132 := physical c6132 f6132 t6132 check6132
theorem check6138 : FifthStrict.CornerKernel.rawCheck f6138 t6138 c6138.box = true := check_of_batch batchCheckOK 10 rfl
theorem area6138 : StrictCut c6138 := physical c6138 f6138 t6138 check6138
theorem check6147 : FifthStrict.CornerKernel.rawCheck f6147 t6147 c6147.box = true := check_of_batch batchCheckOK 11 rfl
theorem area6147 : StrictCut c6147 := physical c6147 f6147 t6147 check6147
theorem check6157 : FifthStrict.CornerKernel.rawCheck f6157 t6157 c6157.box = true := check_of_batch batchCheckOK 12 rfl
theorem area6157 : StrictCut c6157 := physical c6157 f6157 t6157 check6157
theorem check6159 : FifthStrict.CornerKernel.rawCheck f6159 t6159 c6159.box = true := check_of_batch batchCheckOK 13 rfl
theorem area6159 : StrictCut c6159 := physical c6159 f6159 t6159 check6159
theorem check6163 : FifthStrict.CornerKernel.rawCheck f6163 t6163 c6163.box = true := check_of_batch batchCheckOK 14 rfl
theorem area6163 : StrictCut c6163 := physical c6163 f6163 t6163 check6163
theorem check6165 : FifthStrict.CornerKernel.rawCheck f6165 t6165 c6165.box = true := check_of_batch batchCheckOK 15 rfl
theorem area6165 : StrictCut c6165 := physical c6165 f6165 t6165 check6165
theorem check6167 : FifthStrict.CornerKernel.rawCheck f6167 t6167 c6167.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6167 : StrictCut c6167 := physical c6167 f6167 t6167 check6167
theorem check6173 : FifthStrict.CornerKernel.rawCheck f6173 t6173 c6173.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6173 : StrictCut c6173 := physical c6173 f6173 t6173 check6173
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6052
  · exact area6054
  · exact area6056
  · exact area6060
  · exact area6065
  · exact area6073
  · exact area6074
  · exact area6087
  · exact area6100
  · exact area6132
  · exact area6138
  · exact area6147
  · exact area6157
  · exact area6159
  · exact area6163
  · exact area6165
  · exact area6167
  · exact area6173
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0432
