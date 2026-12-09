import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0036
def c3926 : Cut := ⟨3926,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3926 : AnnotatedLeaf := [⟨⟨44225883224298814,[0, 9, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27831710813629121,[2, 1, 8, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t3926 : CornerProof.Search := .done
def c3927 : Cut := ⟨3927,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3927 : AnnotatedLeaf := [⟨⟨34791165327382073,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37266428710545862,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t3927 : CornerProof.Search := .done
def c3929 : Cut := ⟨3929,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3929 : AnnotatedLeaf := [⟨⟨35153045193939198,[0, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36904548843988737,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t3929 : CornerProof.Search := .done
def c3931 : Cut := ⟨3931,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3931 : AnnotatedLeaf := [⟨⟨35116905067937446,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨36940688969990489,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3931 : CornerProof.Search := .done
def c3937 : Cut := ⟨3937,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3937 : AnnotatedLeaf := [⟨⟨26267158285467978,[0, 6, 2, 7, 11, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨45790435752459957,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3937 : CornerProof.Search := .done
def c3938 : Cut := ⟨3938,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3938 : AnnotatedLeaf := [⟨⟨26267158285467978,[0, 6, 2, 7, 11, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨45790435752459957,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3938 : CornerProof.Search := .done
def c3942 : Cut := ⟨3942,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3942 : AnnotatedLeaf := [⟨⟨26267158285467978,[0, 6, 2, 7, 11, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨45790435752459957,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3942 : CornerProof.Search := .done
def c3968 : Cut := ⟨3968,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3968 : AnnotatedLeaf := [⟨⟨31475424401145307,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40582169636782628,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3968 : CornerProof.Search := .done
def c3974 : Cut := ⟨3974,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3974 : AnnotatedLeaf := [⟨⟨31475424401145307,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40582169636782628,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3974 : CornerProof.Search := .done
def c3977 : Cut := ⟨3977,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3977 : AnnotatedLeaf := [⟨⟨29398497847781381,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42659096190146554,[0, 9, 6, 2, 7, 10, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t3977 : CornerProof.Search := .done
def c4006 : Cut := ⟨4006,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4006 : AnnotatedLeaf := [⟨⟨37279013209056616,[0, 9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨34778580828871319,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t4006 : CornerProof.Search := .done
def c4024 : Cut := ⟨4024,[(70742377520284405,71331897332953441),(343984810692382908,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7803612254326228),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4024 : AnnotatedLeaf := [⟨⟨50850952743536504,[0, 6, 2, 7, 10, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21206641294391431,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t4024 : CornerProof.Search := .done
def c4067 : Cut := ⟨4067,[(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9552697759606245),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4067 : AnnotatedLeaf := [⟨⟨53067701942041853,[2, 7, 10, 1, 8, 12, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18989892095886082,[2, 7, 1, 8, 12, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4067 : CornerProof.Search := .done
def c4068 : Cut := ⟨4068,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-16392382067688)]⟩
def f4068 : AnnotatedLeaf := [⟨⟨53067701942041853,[2, 7, 10, 1, 8, 12, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18989892095886082,[2, 7, 1, 8, 12, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4068 : CornerProof.Search := .done
def c4069 : Cut := ⟨4069,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-50466977136343)]⟩
def f4069 : AnnotatedLeaf := [⟨⟨53067701942041853,[2, 7, 10, 1, 8, 12, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18989892095886082,[2, 7, 1, 8, 12, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4069 : CornerProof.Search := .done
def c4070 : Cut := ⟨4070,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-16364279606013)]⟩
def f4070 : AnnotatedLeaf := [⟨⟨1704516766474850,[2, 7, 1, 11, 12, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨70353077271453085,[2, 7, 1, 8, 12, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4070 : CornerProof.Search := .done
def c4071 : Cut := ⟨4071,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-50439595250609)]⟩
def f4071 : AnnotatedLeaf := [⟨⟨53067701942041853,[2, 7, 10, 1, 8, 12, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18989892095886082,[2, 7, 1, 8, 12, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4071 : CornerProof.Search := .done
def c4076 : Cut := ⟨4076,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f4076 : AnnotatedLeaf := [⟨⟨1016651154736306,[9, 6, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨71040942883191629,[9, 6, 2, 7, 1, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩]
def t4076 : CornerProof.Search := .done
def cuts : List Cut := [c3926,c3927,c3929,c3931,c3937,c3938,c3942,c3968,c3974,c3977,c4006,c4024,c4067,c4068,c4069,c4070,c4071,c4076]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3926,t3926,c3926.box),(f3927,t3927,c3927.box),(f3929,t3929,c3929.box),(f3931,t3931,c3931.box),(f3937,t3937,c3937.box),(f3938,t3938,c3938.box),(f3942,t3942,c3942.box),(f3968,t3968,c3968.box),(f3974,t3974,c3974.box),(f3977,t3977,c3977.box),(f4006,t4006,c4006.box),(f4024,t4024,c4024.box),(f4067,t4067,c4067.box),(f4068,t4068,c4068.box),(f4069,t4069,c4069.box),(f4070,t4070,c4070.box),(f4071,t4071,c4071.box),(f4076,t4076,c4076.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3926 : FifthStrict.CornerKernel.rawCheck f3926 t3926 c3926.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3926 : StrictCut c3926 := physical c3926 f3926 t3926 check3926
theorem check3927 : FifthStrict.CornerKernel.rawCheck f3927 t3927 c3927.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3927 : StrictCut c3927 := physical c3927 f3927 t3927 check3927
theorem check3929 : FifthStrict.CornerKernel.rawCheck f3929 t3929 c3929.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3929 : StrictCut c3929 := physical c3929 f3929 t3929 check3929
theorem check3931 : FifthStrict.CornerKernel.rawCheck f3931 t3931 c3931.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3931 : StrictCut c3931 := physical c3931 f3931 t3931 check3931
theorem check3937 : FifthStrict.CornerKernel.rawCheck f3937 t3937 c3937.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3937 : StrictCut c3937 := physical c3937 f3937 t3937 check3937
theorem check3938 : FifthStrict.CornerKernel.rawCheck f3938 t3938 c3938.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3938 : StrictCut c3938 := physical c3938 f3938 t3938 check3938
theorem check3942 : FifthStrict.CornerKernel.rawCheck f3942 t3942 c3942.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3942 : StrictCut c3942 := physical c3942 f3942 t3942 check3942
theorem check3968 : FifthStrict.CornerKernel.rawCheck f3968 t3968 c3968.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3968 : StrictCut c3968 := physical c3968 f3968 t3968 check3968
theorem check3974 : FifthStrict.CornerKernel.rawCheck f3974 t3974 c3974.box = true := check_of_batch batchCheckOK 8 rfl
theorem area3974 : StrictCut c3974 := physical c3974 f3974 t3974 check3974
theorem check3977 : FifthStrict.CornerKernel.rawCheck f3977 t3977 c3977.box = true := check_of_batch batchCheckOK 9 rfl
theorem area3977 : StrictCut c3977 := physical c3977 f3977 t3977 check3977
theorem check4006 : FifthStrict.CornerKernel.rawCheck f4006 t4006 c4006.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4006 : StrictCut c4006 := physical c4006 f4006 t4006 check4006
theorem check4024 : FifthStrict.CornerKernel.rawCheck f4024 t4024 c4024.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4024 : StrictCut c4024 := physical c4024 f4024 t4024 check4024
theorem check4067 : FifthStrict.CornerKernel.rawCheck f4067 t4067 c4067.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4067 : StrictCut c4067 := physical c4067 f4067 t4067 check4067
theorem check4068 : FifthStrict.CornerKernel.rawCheck f4068 t4068 c4068.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4068 : StrictCut c4068 := physical c4068 f4068 t4068 check4068
theorem check4069 : FifthStrict.CornerKernel.rawCheck f4069 t4069 c4069.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4069 : StrictCut c4069 := physical c4069 f4069 t4069 check4069
theorem check4070 : FifthStrict.CornerKernel.rawCheck f4070 t4070 c4070.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4070 : StrictCut c4070 := physical c4070 f4070 t4070 check4070
theorem check4071 : FifthStrict.CornerKernel.rawCheck f4071 t4071 c4071.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4071 : StrictCut c4071 := physical c4071 f4071 t4071 check4071
theorem check4076 : FifthStrict.CornerKernel.rawCheck f4076 t4076 c4076.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4076 : StrictCut c4076 := physical c4076 f4076 t4076 check4076
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3926
  · exact area3927
  · exact area3929
  · exact area3931
  · exact area3937
  · exact area3938
  · exact area3942
  · exact area3968
  · exact area3974
  · exact area3977
  · exact area4006
  · exact area4024
  · exact area4067
  · exact area4068
  · exact area4069
  · exact area4070
  · exact area4071
  · exact area4076
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0036
