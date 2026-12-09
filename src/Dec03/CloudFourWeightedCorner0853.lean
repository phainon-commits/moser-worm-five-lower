import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0853
def c31003 : Cut := ⟨31003,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f31003 : AnnotatedLeaf := [⟨⟨9061858902986432,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3967667236488140,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29560766649638400,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29467301248814962,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31003 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))))
def c31021 : Cut := ⟨31021,[(60131020892241743,61310060517579817),(334257733783343802,337794852659358022),(1768559438007110,3537118876014220),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-7479166181771017,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f31021 : AnnotatedLeaf := [⟨⟨26887662125569196,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨3888535168094222,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨12878935771061939,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28402460973202578,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t31021 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) .done .done)))))
def c31144 : Cut := ⟨31144,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-90423633606315),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f31144 : AnnotatedLeaf := [⟨⟨13129699958187754,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2004904339604671,[0, 9, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24852533182975384,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32070456557160126,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t31144 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (0,3) (.branch (0,0) (.branch (1,1) .done .done) .done) .done)))
def c31323 : Cut := ⟨31323,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31323 : AnnotatedLeaf := [⟨⟨12918835934338284,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5841930864029741,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31710307194071108,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21586520045488801,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t31323 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)))
def c31344 : Cut := ⟨31344,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31344 : AnnotatedLeaf := [⟨⟨3668300647408243,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19484687454850531,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19091004608876795,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29813601326792365,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t31344 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (0,3) (.branch (0,0) .done .done) .done))))
def c31404 : Cut := ⟨31404,[(66026219018932111,70742377520284405),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-2152720621883098,0)]⟩
def f31404 : AnnotatedLeaf := [⟨⟨10672379996803319,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18639949506530062,[2, 7, 10, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24169058616902323,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18576205917692230,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t31404 : CornerProof.Search := (.branch (0,3) (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)) .done)
def c31830 : Cut := ⟨31830,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,0),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31830 : AnnotatedLeaf := [⟨⟨26405556712263241,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨19248813117720461,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4050845551071536,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22352378656872697,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31830 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done))) .done)
def c31871 : Cut := ⟨31871,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31871 : AnnotatedLeaf := [⟨⟨18238435459474720,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25645039417268965,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20375850041715259,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7798269119468989,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31871 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (1,3) (.branch (0,0) .done .done) .done))) .done)
def cuts : List Cut := [c31003,c31021,c31144,c31323,c31344,c31404,c31830,c31871]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31003,t31003,c31003.box),(f31021,t31021,c31021.box),(f31144,t31144,c31144.box),(f31323,t31323,c31323.box),(f31344,t31344,c31344.box),(f31404,t31404,c31404.box),(f31830,t31830,c31830.box),(f31871,t31871,c31871.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31003 : FifthStrict.CornerKernel.rawCheck f31003 t31003 c31003.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31003 : StrictCut c31003 := physical c31003 f31003 t31003 check31003
theorem check31021 : FifthStrict.CornerKernel.rawCheck f31021 t31021 c31021.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31021 : StrictCut c31021 := physical c31021 f31021 t31021 check31021
theorem check31144 : FifthStrict.CornerKernel.rawCheck f31144 t31144 c31144.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31144 : StrictCut c31144 := physical c31144 f31144 t31144 check31144
theorem check31323 : FifthStrict.CornerKernel.rawCheck f31323 t31323 c31323.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31323 : StrictCut c31323 := physical c31323 f31323 t31323 check31323
theorem check31344 : FifthStrict.CornerKernel.rawCheck f31344 t31344 c31344.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31344 : StrictCut c31344 := physical c31344 f31344 t31344 check31344
theorem check31404 : FifthStrict.CornerKernel.rawCheck f31404 t31404 c31404.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31404 : StrictCut c31404 := physical c31404 f31404 t31404 check31404
theorem check31830 : FifthStrict.CornerKernel.rawCheck f31830 t31830 c31830.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31830 : StrictCut c31830 := physical c31830 f31830 t31830 check31830
theorem check31871 : FifthStrict.CornerKernel.rawCheck f31871 t31871 c31871.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31871 : StrictCut c31871 := physical c31871 f31871 t31871 check31871
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31003
  · exact area31021
  · exact area31144
  · exact area31323
  · exact area31344
  · exact area31404
  · exact area31830
  · exact area31871
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0853
