import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0302
def c18803 : Cut := ⟨18803,[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,12634113767128740),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f18803 : AnnotatedLeaf := [⟨⟨33192543536414233,[8, 12, 9, 2, 6, 10, 1, 7]⟩,.terminal⟩,⟨⟨16674638725179005,[8, 12, 9, 2, 6, 1, 7]⟩,.terminal⟩,⟨⟨22190411776334697,[4, 12, 9, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩]
def t18803 : CornerProof.Search := .done
def c18804 : Cut := ⟨18804,[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f18804 : AnnotatedLeaf := [⟨⟨33192543536414233,[8, 12, 9, 2, 6, 10, 1, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨16674638725179005,[8, 12, 9, 2, 6, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨22190411776334697,[4, 12, 9, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩]
def t18804 : CornerProof.Search := .done
def c18805 : Cut := ⟨18805,[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f18805 : AnnotatedLeaf := [⟨⟨33192543536414233,[8, 12, 9, 2, 6, 10, 1, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨16674638725179005,[8, 12, 9, 2, 6, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨22190411776334697,[4, 12, 9, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩]
def t18805 : CornerProof.Search := .done
def c18829 : Cut := ⟨18829,[(11790396253380733,14148475504056880),(367860363105478894,396157314113592655),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]⟩
def f18829 : AnnotatedLeaf := [⟨⟨620870640142532,[0, 6, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8091851205331629,[0, 9, 2, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨63344872192453773,[0, 9, 2, 10, 3, 1, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18829 : CornerProof.Search := .done
def c18844 : Cut := ⟨18844,[(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(5305678314021330,7074237752028440),(10878787173485113,11558711371827932),(-7534522176590841,-7265432098855454),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f18844 : AnnotatedLeaf := [⟨⟨24455213830858550,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30248923044017810,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17353457163051574,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩]
def t18844 : CornerProof.Search := .done
def c18854 : Cut := ⟨18854,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f18854 : AnnotatedLeaf := [⟨⟨28445350113921978,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21706711125124268,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21905532798881689,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t18854 : CornerProof.Search := .done
def c18866 : Cut := ⟨18866,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f18866 : AnnotatedLeaf := [⟨⟨30522326675256167,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17563642085862537,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23971625276809231,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18866 : CornerProof.Search := .done
def c18870 : Cut := ⟨18870,[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(1359848396685639,2719696793371278),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11839963420357035,-11301783264886261),(0,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f18870 : AnnotatedLeaf := [⟨⟨13842695799962213,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18267303586905324,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39947594651060398,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t18870 : CornerProof.Search := .done
def c18872 : Cut := ⟨18872,[(4716158501352293,7074237752028440),(431528502873734856,438602740625763297),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]⟩
def f18872 : AnnotatedLeaf := [⟨⟨17486347129717151,[8, 11, 2, 12, 1, 9, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26598676540662034,[0, 6, 12, 1, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27972570367548749,[2, 6, 12, 1, 9, 4, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t18872 : CornerProof.Search := .done
def c18910 : Cut := ⟨18910,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f18910 : AnnotatedLeaf := [⟨⟨17151947058012788,[0, 6, 2, 7, 1, 3, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨10272236816963877,[0, 6, 2, 7, 10, 11, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44633410162951270,[0, 9, 6, 2, 7, 10, 11, 1, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t18910 : CornerProof.Search := .done
def c18911 : Cut := ⟨18911,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18911 : AnnotatedLeaf := [⟨⟨17286846241078328,[0, 6, 2, 7, 10, 11, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨12264895627252385,[0, 9, 2, 7, 10, 11, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨42505852169597221,[0, 6, 2, 7, 10, 11, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t18911 : CornerProof.Search := .done
def c18924 : Cut := ⟨18924,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18924 : AnnotatedLeaf := [⟨⟨45112177867964866,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨614598819215065,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26330817350748003,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t18924 : CornerProof.Search := .done
def c18932 : Cut := ⟨18932,[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f18932 : AnnotatedLeaf := [⟨⟨23781550265828060,[9, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨41229037977507143,[0, 2, 5, 10, 1, 11, 6, 7, 8]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7047005794592732,[9, 2, 5, 10, 1, 6, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t18932 : CornerProof.Search := .done
def c18933 : Cut := ⟨18933,[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f18933 : AnnotatedLeaf := [⟨⟨23781550265828060,[9, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨41229037977507143,[0, 2, 5, 10, 1, 11, 6, 7, 8]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7047005794592732,[9, 2, 5, 10, 1, 6, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t18933 : CornerProof.Search := .done
def c18936 : Cut := ⟨18936,[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f18936 : AnnotatedLeaf := [⟨⟨23781550265828060,[9, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨41229037977507143,[0, 2, 5, 10, 1, 11, 6, 7, 8]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7047005794592732,[9, 2, 5, 10, 1, 6, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t18936 : CornerProof.Search := .done
def c18941 : Cut := ⟨18941,[(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(11121672426284697,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f18941 : AnnotatedLeaf := [⟨⟨14209594852441646,[9, 2, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10969865749533504,[9, 2, 10, 1, 6, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46878133435952785,[9, 2, 5, 1, 11, 6, 4, 8]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t18941 : CornerProof.Search := .done
def c18943 : Cut := ⟨18943,[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10213189015628952),(-16318180760227671,-10878787173485114),(9869063563782019,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f18943 : AnnotatedLeaf := [⟨⟨37423557572162562,[9, 2, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨2791520128170988,[9, 2, 5, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31842516337594384,[9, 2, 10, 1, 6, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t18943 : CornerProof.Search := .done
def c18946 : Cut := ⟨18946,[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-20804165908735595,-16318180760227671),(9125342003621817,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15144998821905179),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f18946 : AnnotatedLeaf := [⟨⟨14209594852441646,[9, 2, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10969865749533504,[9, 2, 10, 1, 6, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨46878133435952785,[9, 2, 5, 1, 11, 6, 4, 8]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t18946 : CornerProof.Search := .done
def cuts : List Cut := [c18803,c18804,c18805,c18829,c18844,c18854,c18866,c18870,c18872,c18910,c18911,c18924,c18932,c18933,c18936,c18941,c18943,c18946]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18803,t18803,c18803.box),(f18804,t18804,c18804.box),(f18805,t18805,c18805.box),(f18829,t18829,c18829.box),(f18844,t18844,c18844.box),(f18854,t18854,c18854.box),(f18866,t18866,c18866.box),(f18870,t18870,c18870.box),(f18872,t18872,c18872.box),(f18910,t18910,c18910.box),(f18911,t18911,c18911.box),(f18924,t18924,c18924.box),(f18932,t18932,c18932.box),(f18933,t18933,c18933.box),(f18936,t18936,c18936.box),(f18941,t18941,c18941.box),(f18943,t18943,c18943.box),(f18946,t18946,c18946.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18803 : FifthStrict.CornerKernel.rawCheck f18803 t18803 c18803.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18803 : StrictCut c18803 := physical c18803 f18803 t18803 check18803
theorem check18804 : FifthStrict.CornerKernel.rawCheck f18804 t18804 c18804.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18804 : StrictCut c18804 := physical c18804 f18804 t18804 check18804
theorem check18805 : FifthStrict.CornerKernel.rawCheck f18805 t18805 c18805.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18805 : StrictCut c18805 := physical c18805 f18805 t18805 check18805
theorem check18829 : FifthStrict.CornerKernel.rawCheck f18829 t18829 c18829.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18829 : StrictCut c18829 := physical c18829 f18829 t18829 check18829
theorem check18844 : FifthStrict.CornerKernel.rawCheck f18844 t18844 c18844.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18844 : StrictCut c18844 := physical c18844 f18844 t18844 check18844
theorem check18854 : FifthStrict.CornerKernel.rawCheck f18854 t18854 c18854.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18854 : StrictCut c18854 := physical c18854 f18854 t18854 check18854
theorem check18866 : FifthStrict.CornerKernel.rawCheck f18866 t18866 c18866.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18866 : StrictCut c18866 := physical c18866 f18866 t18866 check18866
theorem check18870 : FifthStrict.CornerKernel.rawCheck f18870 t18870 c18870.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18870 : StrictCut c18870 := physical c18870 f18870 t18870 check18870
theorem check18872 : FifthStrict.CornerKernel.rawCheck f18872 t18872 c18872.box = true := check_of_batch batchCheckOK 8 rfl
theorem area18872 : StrictCut c18872 := physical c18872 f18872 t18872 check18872
theorem check18910 : FifthStrict.CornerKernel.rawCheck f18910 t18910 c18910.box = true := check_of_batch batchCheckOK 9 rfl
theorem area18910 : StrictCut c18910 := physical c18910 f18910 t18910 check18910
theorem check18911 : FifthStrict.CornerKernel.rawCheck f18911 t18911 c18911.box = true := check_of_batch batchCheckOK 10 rfl
theorem area18911 : StrictCut c18911 := physical c18911 f18911 t18911 check18911
theorem check18924 : FifthStrict.CornerKernel.rawCheck f18924 t18924 c18924.box = true := check_of_batch batchCheckOK 11 rfl
theorem area18924 : StrictCut c18924 := physical c18924 f18924 t18924 check18924
theorem check18932 : FifthStrict.CornerKernel.rawCheck f18932 t18932 c18932.box = true := check_of_batch batchCheckOK 12 rfl
theorem area18932 : StrictCut c18932 := physical c18932 f18932 t18932 check18932
theorem check18933 : FifthStrict.CornerKernel.rawCheck f18933 t18933 c18933.box = true := check_of_batch batchCheckOK 13 rfl
theorem area18933 : StrictCut c18933 := physical c18933 f18933 t18933 check18933
theorem check18936 : FifthStrict.CornerKernel.rawCheck f18936 t18936 c18936.box = true := check_of_batch batchCheckOK 14 rfl
theorem area18936 : StrictCut c18936 := physical c18936 f18936 t18936 check18936
theorem check18941 : FifthStrict.CornerKernel.rawCheck f18941 t18941 c18941.box = true := check_of_batch batchCheckOK 15 rfl
theorem area18941 : StrictCut c18941 := physical c18941 f18941 t18941 check18941
theorem check18943 : FifthStrict.CornerKernel.rawCheck f18943 t18943 c18943.box = true := check_of_batch batchCheckOK 16 rfl
theorem area18943 : StrictCut c18943 := physical c18943 f18943 t18943 check18943
theorem check18946 : FifthStrict.CornerKernel.rawCheck f18946 t18946 c18946.box = true := check_of_batch batchCheckOK 17 rfl
theorem area18946 : StrictCut c18946 := physical c18946 f18946 t18946 check18946
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18803
  · exact area18804
  · exact area18805
  · exact area18829
  · exact area18844
  · exact area18854
  · exact area18866
  · exact area18870
  · exact area18872
  · exact area18910
  · exact area18911
  · exact area18924
  · exact area18932
  · exact area18933
  · exact area18936
  · exact area18941
  · exact area18943
  · exact area18946
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0302
