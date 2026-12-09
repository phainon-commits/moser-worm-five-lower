import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0600
def c3916 : Cut := ⟨3916,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3916 : AnnotatedLeaf := [⟨⟨14101109320161783,[6, 2, 7, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨1764562719874625,[0, 6, 2, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12604909688956295,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21084484649292317,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22502527659642913,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t3916 : CornerProof.Search := .done
def c4048 : Cut := ⟨4048,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4048 : AnnotatedLeaf := [⟨⟨19030524436415347,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨16417454867821693,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7128503935208939,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4648341356226511,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 8 .terminal)⟩,⟨⟨24832769442255443,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t4048 : CornerProof.Search := .done
def c4049 : Cut := ⟨4049,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f4049 : AnnotatedLeaf := [⟨⟨23552585675276510,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5017220686312920,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3936472571216871,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨26494693567849920,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13056621537271712,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩]
def t4049 : CornerProof.Search := .done
def c4111 : Cut := ⟨4111,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4111 : AnnotatedLeaf := [⟨⟨5713199978122914,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10233400522238244,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨46673304706047852,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2292974675840024,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7144714155678900,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t4111 : CornerProof.Search := .done
def c4163 : Cut := ⟨4163,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8024031030168696,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-459491821629476)]⟩
def f4163 : AnnotatedLeaf := [⟨⟨18937549963980090,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25489078511548987,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7460094824457786,[0, 6, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨10295079300718919,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨9875791437222152,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t4163 : CornerProof.Search := .done
def c4164 : Cut := ⟨4164,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8024031030168696,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-446281502914502)]⟩
def f4164 : AnnotatedLeaf := [⟨⟨17200639345817519,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨126745921205795,[0, 6, 2, 10, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3295199395846779,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12505126854748364,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨38929882520309477,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4164 : CornerProof.Search := .done
def c4171 : Cut := ⟨4171,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f4171 : AnnotatedLeaf := [⟨⟨17200639345817519,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨126745921205795,[0, 6, 2, 10, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3295199395846779,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨12505126854748364,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38929882520309477,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4171 : CornerProof.Search := .done
def c4195 : Cut := ⟨4195,[(66026219018932111,68384298269608258),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4195 : AnnotatedLeaf := [⟨⟨16845952429258399,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5055523621038024,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3013959329906646,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5067980937907758,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42074177719817107,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t4195 : CornerProof.Search := .done
def c4200 : Cut := ⟨4200,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4200 : AnnotatedLeaf := [⟨⟨11630543443610920,[9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1570641827202912,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨7610645836545139,[9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27727652225906167,[9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23518110704662795,[2, 7, 10, 1, 8, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4200 : CornerProof.Search := .done
def c4214 : Cut := ⟨4214,[(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8879972565267777,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4214 : AnnotatedLeaf := [⟨⟨16845952429258399,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5055523621038024,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3013959329906646,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5067980937907758,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42074177719817107,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t4214 : CornerProof.Search := .done
def c4215 : Cut := ⟨4215,[(68384298269608258,70742377520284405),(345311230270888240,345753370130390018),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8879972565267777,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4215 : AnnotatedLeaf := [⟨⟨16845952429258399,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5055523621038024,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3013959329906646,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨5067980937907758,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42074177719817107,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t4215 : CornerProof.Search := .done
def c4219 : Cut := ⟨4219,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4219 : AnnotatedLeaf := [⟨⟨11630543443610920,[9, 6, 2, 7, 1, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨1570641827202912,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨7610645836545139,[9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨27727652225906167,[9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23518110704662795,[2, 7, 10, 1, 8, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4219 : CornerProof.Search := .done
def c4222 : Cut := ⟨4222,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4222 : AnnotatedLeaf := [⟨⟨16845952429258399,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5055523621038024,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3013959329906646,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5067980937907758,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42074177719817107,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t4222 : CornerProof.Search := .done
def c4239 : Cut := ⟨4239,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4239 : AnnotatedLeaf := [⟨⟨15683499993957391,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3459151391042930,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2990356501677593,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨47071468525564430,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2853117625685589,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4239 : CornerProof.Search := .done
def c4240 : Cut := ⟨4240,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f4240 : AnnotatedLeaf := [⟨⟨15683499993957391,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3459151391042930,[0, 6, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨2990356501677593,[0, 6, 2, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨47071468525564430,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨2853117625685589,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩]
def t4240 : CornerProof.Search := .done
def c4243 : Cut := ⟨4243,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4243 : AnnotatedLeaf := [⟨⟨15683499993957391,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3459151391042930,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2990356501677593,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨47071468525564430,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2853117625685589,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4243 : CornerProof.Search := .done
def c4250 : Cut := ⟨4250,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4250 : AnnotatedLeaf := [⟨⟨15683499993957391,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3459151391042930,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2990356501677593,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨47071468525564430,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2853117625685589,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4250 : CornerProof.Search := .done
def c4272 : Cut := ⟨4272,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4272 : AnnotatedLeaf := [⟨⟨4689998062822621,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨215192366274111,[6, 2, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨14699000706809026,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20145116324880483,[6, 2, 7, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32308286577141693,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t4272 : CornerProof.Search := .done
def cuts : List Cut := [c3916,c4048,c4049,c4111,c4163,c4164,c4171,c4195,c4200,c4214,c4215,c4219,c4222,c4239,c4240,c4243,c4250,c4272]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3916,t3916,c3916.box),(f4048,t4048,c4048.box),(f4049,t4049,c4049.box),(f4111,t4111,c4111.box),(f4163,t4163,c4163.box),(f4164,t4164,c4164.box),(f4171,t4171,c4171.box),(f4195,t4195,c4195.box),(f4200,t4200,c4200.box),(f4214,t4214,c4214.box),(f4215,t4215,c4215.box),(f4219,t4219,c4219.box),(f4222,t4222,c4222.box),(f4239,t4239,c4239.box),(f4240,t4240,c4240.box),(f4243,t4243,c4243.box),(f4250,t4250,c4250.box),(f4272,t4272,c4272.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3916 : FifthStrict.CornerKernel.rawCheck f3916 t3916 c3916.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3916 : StrictCut c3916 := physical c3916 f3916 t3916 check3916
theorem check4048 : FifthStrict.CornerKernel.rawCheck f4048 t4048 c4048.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4048 : StrictCut c4048 := physical c4048 f4048 t4048 check4048
theorem check4049 : FifthStrict.CornerKernel.rawCheck f4049 t4049 c4049.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4049 : StrictCut c4049 := physical c4049 f4049 t4049 check4049
theorem check4111 : FifthStrict.CornerKernel.rawCheck f4111 t4111 c4111.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4111 : StrictCut c4111 := physical c4111 f4111 t4111 check4111
theorem check4163 : FifthStrict.CornerKernel.rawCheck f4163 t4163 c4163.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4163 : StrictCut c4163 := physical c4163 f4163 t4163 check4163
theorem check4164 : FifthStrict.CornerKernel.rawCheck f4164 t4164 c4164.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4164 : StrictCut c4164 := physical c4164 f4164 t4164 check4164
theorem check4171 : FifthStrict.CornerKernel.rawCheck f4171 t4171 c4171.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4171 : StrictCut c4171 := physical c4171 f4171 t4171 check4171
theorem check4195 : FifthStrict.CornerKernel.rawCheck f4195 t4195 c4195.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4195 : StrictCut c4195 := physical c4195 f4195 t4195 check4195
theorem check4200 : FifthStrict.CornerKernel.rawCheck f4200 t4200 c4200.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4200 : StrictCut c4200 := physical c4200 f4200 t4200 check4200
theorem check4214 : FifthStrict.CornerKernel.rawCheck f4214 t4214 c4214.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4214 : StrictCut c4214 := physical c4214 f4214 t4214 check4214
theorem check4215 : FifthStrict.CornerKernel.rawCheck f4215 t4215 c4215.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4215 : StrictCut c4215 := physical c4215 f4215 t4215 check4215
theorem check4219 : FifthStrict.CornerKernel.rawCheck f4219 t4219 c4219.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4219 : StrictCut c4219 := physical c4219 f4219 t4219 check4219
theorem check4222 : FifthStrict.CornerKernel.rawCheck f4222 t4222 c4222.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4222 : StrictCut c4222 := physical c4222 f4222 t4222 check4222
theorem check4239 : FifthStrict.CornerKernel.rawCheck f4239 t4239 c4239.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4239 : StrictCut c4239 := physical c4239 f4239 t4239 check4239
theorem check4240 : FifthStrict.CornerKernel.rawCheck f4240 t4240 c4240.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4240 : StrictCut c4240 := physical c4240 f4240 t4240 check4240
theorem check4243 : FifthStrict.CornerKernel.rawCheck f4243 t4243 c4243.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4243 : StrictCut c4243 := physical c4243 f4243 t4243 check4243
theorem check4250 : FifthStrict.CornerKernel.rawCheck f4250 t4250 c4250.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4250 : StrictCut c4250 := physical c4250 f4250 t4250 check4250
theorem check4272 : FifthStrict.CornerKernel.rawCheck f4272 t4272 c4272.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4272 : StrictCut c4272 := physical c4272 f4272 t4272 check4272
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3916
  · exact area4048
  · exact area4049
  · exact area4111
  · exact area4163
  · exact area4164
  · exact area4171
  · exact area4195
  · exact area4200
  · exact area4214
  · exact area4215
  · exact area4219
  · exact area4222
  · exact area4239
  · exact area4240
  · exact area4243
  · exact area4250
  · exact area4272
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0600
