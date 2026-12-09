import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0242
def c8823 : Cut := ⟨8823,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-639298577184198)]⟩
def f8823 : AnnotatedLeaf := [⟨⟨12051128199685,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26631868718434101,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨45413674191294148,[6, 2, 7, 10, 1, 12, 0]⟩,.terminal⟩]
def t8823 : CornerProof.Search := .done
def c8831 : Cut := ⟨8831,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8831 : AnnotatedLeaf := [⟨⟨1162381440562546,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨10575057486511161,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨60320155110854227,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t8831 : CornerProof.Search := .done
def c8834 : Cut := ⟨8834,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f8834 : AnnotatedLeaf := [⟨⟨2135740826308811,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33706404253897206,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨36215448957721917,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t8834 : CornerProof.Search := .done
def c8840 : Cut := ⟨8840,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f8840 : AnnotatedLeaf := [⟨⟨24415298583049937,[6, 2, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17817198780108762,[6, 2, 10, 1, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨29825096674769236,[6, 2, 1, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t8840 : CornerProof.Search := .done
def c8841 : Cut := ⟨8841,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-18357953355256130,-17678029156913310),(-9418152720738551,-9149062643003164),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f8841 : AnnotatedLeaf := [⟨⟨24415298583049937,[6, 2, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17817198780108762,[6, 2, 10, 1, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨29825096674769236,[6, 2, 1, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t8841 : CornerProof.Search := .done
def c8858 : Cut := ⟨8858,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f8858 : AnnotatedLeaf := [⟨⟨13137764860285261,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10533308335906960,[6, 2, 1, 8, 5, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨48386520841735714,[9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8858 : CornerProof.Search := .done
def c8876 : Cut := ⟨8876,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9297016339113418),(-1359848396685640,0),(-4059959035277484,-2152720621883098)]⟩
def f8876 : AnnotatedLeaf := [⟨⟨21272355226080636,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35317775194978177,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15467463616869121,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8876 : CornerProof.Search := .done
def c8877 : Cut := ⟨8877,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9243713175075742),(-4079545190056918,-2719696793371279),(-2152720621883098,-411365275147484)]⟩
def f8877 : AnnotatedLeaf := [⟨⟨6367515357904616,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨23914646382842085,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨41775432297181233,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t8877 : CornerProof.Search := .done
def c8881 : Cut := ⟨8881,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8940232529721843),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8881 : AnnotatedLeaf := [⟨⟨21272355226080636,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35317775194978177,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15467463616869121,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8881 : CornerProof.Search := .done
def c8885 : Cut := ⟨8885,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8885 : AnnotatedLeaf := [⟨⟨4330402426686496,[2, 10, 1, 11, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨50115874419723557,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17611317191517881,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t8885 : CornerProof.Search := .done
def c8886 : Cut := ⟨8886,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f8886 : AnnotatedLeaf := [⟨⟨2089465727648030,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33720250913225129,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨36247877397054776,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t8886 : CornerProof.Search := .done
def c8887 : Cut := ⟨8887,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f8887 : AnnotatedLeaf := [⟨⟨12797436758789096,[2, 10, 1, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨41722439299363450,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17537717979775388,[6, 2, 7, 10, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t8887 : CornerProof.Search := .done
def c8899 : Cut := ⟨8899,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f8899 : AnnotatedLeaf := [⟨⟨23793299160696800,[2, 7, 1, 11, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26904667240246650,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨21359627636984484,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t8899 : CornerProof.Search := .done
def c8901 : Cut := ⟨8901,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8901 : AnnotatedLeaf := [⟨⟨1606790167770385,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3684186032244280,[6, 2, 7, 10, 1, 3, 12, 4, 0]⟩,.terminal⟩,⟨⟨66766617837913269,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8901 : CornerProof.Search := .done
def c8904 : Cut := ⟨8904,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8904 : AnnotatedLeaf := [⟨⟨1606790167770385,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨3684186032244280,[6, 2, 7, 10, 1, 3, 12, 4, 0]⟩,.terminal⟩,⟨⟨66766617837913269,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t8904 : CornerProof.Search := .done
def c8907 : Cut := ⟨8907,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f8907 : AnnotatedLeaf := [⟨⟨28137624843933681,[6, 2, 7, 1, 3, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12883017918700717,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31036951275293536,[0, 9, 6, 2, 1, 8, 4]⟩,.terminal⟩]
def t8907 : CornerProof.Search := .done
def c8919 : Cut := ⟨8919,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8476337448664696,-8341792409797002),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f8919 : AnnotatedLeaf := [⟨⟨46245572268990593,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1227822995708669,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24584198773228672,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8919 : CornerProof.Search := .done
def c8931 : Cut := ⟨8931,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8931 : AnnotatedLeaf := [⟨⟨17809493661578287,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25100519969317665,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29147580407031983,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t8931 : CornerProof.Search := .done
def cuts : List Cut := [c8823,c8831,c8834,c8840,c8841,c8858,c8876,c8877,c8881,c8885,c8886,c8887,c8899,c8901,c8904,c8907,c8919,c8931]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8823,t8823,c8823.box),(f8831,t8831,c8831.box),(f8834,t8834,c8834.box),(f8840,t8840,c8840.box),(f8841,t8841,c8841.box),(f8858,t8858,c8858.box),(f8876,t8876,c8876.box),(f8877,t8877,c8877.box),(f8881,t8881,c8881.box),(f8885,t8885,c8885.box),(f8886,t8886,c8886.box),(f8887,t8887,c8887.box),(f8899,t8899,c8899.box),(f8901,t8901,c8901.box),(f8904,t8904,c8904.box),(f8907,t8907,c8907.box),(f8919,t8919,c8919.box),(f8931,t8931,c8931.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8823 : FifthStrict.CornerKernel.rawCheck f8823 t8823 c8823.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8823 : StrictCut c8823 := physical c8823 f8823 t8823 check8823
theorem check8831 : FifthStrict.CornerKernel.rawCheck f8831 t8831 c8831.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8831 : StrictCut c8831 := physical c8831 f8831 t8831 check8831
theorem check8834 : FifthStrict.CornerKernel.rawCheck f8834 t8834 c8834.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8834 : StrictCut c8834 := physical c8834 f8834 t8834 check8834
theorem check8840 : FifthStrict.CornerKernel.rawCheck f8840 t8840 c8840.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8840 : StrictCut c8840 := physical c8840 f8840 t8840 check8840
theorem check8841 : FifthStrict.CornerKernel.rawCheck f8841 t8841 c8841.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8841 : StrictCut c8841 := physical c8841 f8841 t8841 check8841
theorem check8858 : FifthStrict.CornerKernel.rawCheck f8858 t8858 c8858.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8858 : StrictCut c8858 := physical c8858 f8858 t8858 check8858
theorem check8876 : FifthStrict.CornerKernel.rawCheck f8876 t8876 c8876.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8876 : StrictCut c8876 := physical c8876 f8876 t8876 check8876
theorem check8877 : FifthStrict.CornerKernel.rawCheck f8877 t8877 c8877.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8877 : StrictCut c8877 := physical c8877 f8877 t8877 check8877
theorem check8881 : FifthStrict.CornerKernel.rawCheck f8881 t8881 c8881.box = true := check_of_batch batchCheckOK 8 rfl
theorem area8881 : StrictCut c8881 := physical c8881 f8881 t8881 check8881
theorem check8885 : FifthStrict.CornerKernel.rawCheck f8885 t8885 c8885.box = true := check_of_batch batchCheckOK 9 rfl
theorem area8885 : StrictCut c8885 := physical c8885 f8885 t8885 check8885
theorem check8886 : FifthStrict.CornerKernel.rawCheck f8886 t8886 c8886.box = true := check_of_batch batchCheckOK 10 rfl
theorem area8886 : StrictCut c8886 := physical c8886 f8886 t8886 check8886
theorem check8887 : FifthStrict.CornerKernel.rawCheck f8887 t8887 c8887.box = true := check_of_batch batchCheckOK 11 rfl
theorem area8887 : StrictCut c8887 := physical c8887 f8887 t8887 check8887
theorem check8899 : FifthStrict.CornerKernel.rawCheck f8899 t8899 c8899.box = true := check_of_batch batchCheckOK 12 rfl
theorem area8899 : StrictCut c8899 := physical c8899 f8899 t8899 check8899
theorem check8901 : FifthStrict.CornerKernel.rawCheck f8901 t8901 c8901.box = true := check_of_batch batchCheckOK 13 rfl
theorem area8901 : StrictCut c8901 := physical c8901 f8901 t8901 check8901
theorem check8904 : FifthStrict.CornerKernel.rawCheck f8904 t8904 c8904.box = true := check_of_batch batchCheckOK 14 rfl
theorem area8904 : StrictCut c8904 := physical c8904 f8904 t8904 check8904
theorem check8907 : FifthStrict.CornerKernel.rawCheck f8907 t8907 c8907.box = true := check_of_batch batchCheckOK 15 rfl
theorem area8907 : StrictCut c8907 := physical c8907 f8907 t8907 check8907
theorem check8919 : FifthStrict.CornerKernel.rawCheck f8919 t8919 c8919.box = true := check_of_batch batchCheckOK 16 rfl
theorem area8919 : StrictCut c8919 := physical c8919 f8919 t8919 check8919
theorem check8931 : FifthStrict.CornerKernel.rawCheck f8931 t8931 c8931.box = true := check_of_batch batchCheckOK 17 rfl
theorem area8931 : StrictCut c8931 := physical c8931 f8931 t8931 check8931
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8823
  · exact area8831
  · exact area8834
  · exact area8840
  · exact area8841
  · exact area8858
  · exact area8876
  · exact area8877
  · exact area8881
  · exact area8885
  · exact area8886
  · exact area8887
  · exact area8899
  · exact area8901
  · exact area8904
  · exact area8907
  · exact area8919
  · exact area8931
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0242
