import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0923
def c20950 : Cut := ⟨20950,[(0,4716158501352293),(438602740625763297,452751216129820178),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]⟩
def f20950 : AnnotatedLeaf := [⟨⟨35405451272523826,[0, 2, 6, 12, 1, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31017685812836368,[0, 2, 6, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5634456952567741,[0, 2, 6, 1, 7, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t20950 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) .done .done))))) .done)
def c21054 : Cut := ⟨21054,[(61310060517579817,62489100142917890),(84890853024341283,91965090776369723),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f21054 : AnnotatedLeaf := [⟨⟨22352770339601117,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2619030962786975,[0, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47085792735539843,[0, 9, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21054 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) .done .done)))) .done))
def c21142 : Cut := ⟨21142,[(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,8159090380113834),(-11065673587654063,-4687299654731087),(0,2719696793371278),(-1076360310941549,0)]⟩
def f21142 : AnnotatedLeaf := [⟨⟨25782734103955814,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨9131624633188390,[2, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37143235300783731,[2, 1, 3, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t21142 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done (.branch (2,3) (.branch (0,1) (.branch (0,0) (.branch (1,1) .done .done) .done) .done) .done)))
def c21186 : Cut := ⟨21186,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f21186 : AnnotatedLeaf := [⟨⟨34132541840225624,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨396905117463923,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37528147080238387,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t21186 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done) .done) .done)
def c21521 : Cut := ⟨21521,[(60720540704910780,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-339962099171410,0),(-3767261088295421,-3229080932824647),(-4759469388399738,-3399620991714099),(-4305441243766195,-3767261088295421),(-2039772595028460,-1699810495857050),(-807270233206162,-538180155470775)]⟩
def f21521 : AnnotatedLeaf := [⟨⟨17195358532980855,[2, 7, 1, 8, 5, 12, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨14362276305144730,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨40499959199802350,[12, 0, 6, 2, 1, 4]⟩,.terminal⟩]
def t21521 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (2,1) (.branch (2,3) .done (.branch (0,0) .done .done)) .done))))
def c21613 : Cut := ⟨21613,[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f21613 : AnnotatedLeaf := [⟨⟨36343294982215889,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15853077237289707,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19861221818422338,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t21613 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (1,1) .done (.branch (0,1) .done (.branch (1,3) .done .done)))) .done))
def c21668 : Cut := ⟨21668,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-11570873342621648,-11301783264886261),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f21668 : AnnotatedLeaf := [⟨⟨7963963603605896,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨43035592363193521,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨21058038071128517,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t21668 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,3) .done .done) .done)))))
def c21815 : Cut := ⟨21815,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]⟩
def f21815 : AnnotatedLeaf := [⟨⟨29047816451913690,[9, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨483923741521570,[9, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨42525853844492675,[9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t21815 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (1,0) .done (.branch (1,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)))) .done)
def cuts : List Cut := [c20950,c21054,c21142,c21186,c21521,c21613,c21668,c21815]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20950,t20950,c20950.box),(f21054,t21054,c21054.box),(f21142,t21142,c21142.box),(f21186,t21186,c21186.box),(f21521,t21521,c21521.box),(f21613,t21613,c21613.box),(f21668,t21668,c21668.box),(f21815,t21815,c21815.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20950 : FifthStrict.CornerKernel.rawCheck f20950 t20950 c20950.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20950 : StrictCut c20950 := physical c20950 f20950 t20950 check20950
theorem check21054 : FifthStrict.CornerKernel.rawCheck f21054 t21054 c21054.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21054 : StrictCut c21054 := physical c21054 f21054 t21054 check21054
theorem check21142 : FifthStrict.CornerKernel.rawCheck f21142 t21142 c21142.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21142 : StrictCut c21142 := physical c21142 f21142 t21142 check21142
theorem check21186 : FifthStrict.CornerKernel.rawCheck f21186 t21186 c21186.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21186 : StrictCut c21186 := physical c21186 f21186 t21186 check21186
theorem check21521 : FifthStrict.CornerKernel.rawCheck f21521 t21521 c21521.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21521 : StrictCut c21521 := physical c21521 f21521 t21521 check21521
theorem check21613 : FifthStrict.CornerKernel.rawCheck f21613 t21613 c21613.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21613 : StrictCut c21613 := physical c21613 f21613 t21613 check21613
theorem check21668 : FifthStrict.CornerKernel.rawCheck f21668 t21668 c21668.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21668 : StrictCut c21668 := physical c21668 f21668 t21668 check21668
theorem check21815 : FifthStrict.CornerKernel.rawCheck f21815 t21815 c21815.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21815 : StrictCut c21815 := physical c21815 f21815 t21815 check21815
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20950
  · exact area21054
  · exact area21142
  · exact area21186
  · exact area21521
  · exact area21613
  · exact area21668
  · exact area21815
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0923
