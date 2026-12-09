import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0536
def c19048 : Cut := ⟨19048,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,6458161865649291)]⟩
def f19048 : AnnotatedLeaf := [⟨⟨26245044124333158,[2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11606099069361157,[4, 7, 9, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25186391245491837,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9020059598741782,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t19048 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c19109 : Cut := ⟨19109,[(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,14148475504056880),(-1359848396685640,0),(4305441243766194,8610882487532388),(0,1359848396685639),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19109 : AnnotatedLeaf := [⟨⟨7912113328924693,[0, 2, 8, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10818929567817223,[0, 8, 5, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨21158845975510386,[0, 2, 8, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32167705165675632,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t19109 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) (.branch (1,0) .done .done))
def c19158 : Cut := ⟨19158,[(0,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,9149062643003162),(-2719696793371279,0),(4844420517954849,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f19158 : AnnotatedLeaf := [⟨⟨13627529878609922,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17496028860109681,[0, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33754304899821889,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7179730399386443,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t19158 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)
def c19197 : Cut := ⟨19197,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f19197 : AnnotatedLeaf := [⟨⟨2562023464574028,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22245739326419274,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36836150838979213,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10413680407955419,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19197 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (1,3) .done .done)))
def c19248 : Cut := ⟨19248,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19248 : AnnotatedLeaf := [⟨⟨36581782992396903,[0, 9, 2, 10, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨17026207510317273,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11231529993003041,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7218073542210717,[0, 9, 2, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t19248 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done))
def c19255 : Cut := ⟨19255,[(66026219018932111,70742377520284405),(198078657056796327,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,16318180760227669),(-11908296357359142,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]⟩
def f19255 : AnnotatedLeaf := [⟨⟨17522756823178199,[0, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33545146348026945,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1003071036448730,[0, 9, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨19986619830274060,[0, 2, 1, 11, 4]⟩,.terminal⟩]
def t19255 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)
def c19434 : Cut := ⟨19434,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19434 : AnnotatedLeaf := [⟨⟨11603615808949323,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37186432891660746,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3884389338309785,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨19383155999008081,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t19434 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def c19605 : Cut := ⟨19605,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-171151197358886)]⟩
def f19605 : AnnotatedLeaf := [⟨⟨13876612530718944,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8105952236072457,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨47101824851767365,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2973204419369167,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t19605 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))
def cuts : List Cut := [c19048,c19109,c19158,c19197,c19248,c19255,c19434,c19605]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19048,t19048,c19048.box),(f19109,t19109,c19109.box),(f19158,t19158,c19158.box),(f19197,t19197,c19197.box),(f19248,t19248,c19248.box),(f19255,t19255,c19255.box),(f19434,t19434,c19434.box),(f19605,t19605,c19605.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19048 : FifthStrict.CornerKernel.rawCheck f19048 t19048 c19048.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19048 : StrictCut c19048 := physical c19048 f19048 t19048 check19048
theorem check19109 : FifthStrict.CornerKernel.rawCheck f19109 t19109 c19109.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19109 : StrictCut c19109 := physical c19109 f19109 t19109 check19109
theorem check19158 : FifthStrict.CornerKernel.rawCheck f19158 t19158 c19158.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19158 : StrictCut c19158 := physical c19158 f19158 t19158 check19158
theorem check19197 : FifthStrict.CornerKernel.rawCheck f19197 t19197 c19197.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19197 : StrictCut c19197 := physical c19197 f19197 t19197 check19197
theorem check19248 : FifthStrict.CornerKernel.rawCheck f19248 t19248 c19248.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19248 : StrictCut c19248 := physical c19248 f19248 t19248 check19248
theorem check19255 : FifthStrict.CornerKernel.rawCheck f19255 t19255 c19255.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19255 : StrictCut c19255 := physical c19255 f19255 t19255 check19255
theorem check19434 : FifthStrict.CornerKernel.rawCheck f19434 t19434 c19434.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19434 : StrictCut c19434 := physical c19434 f19434 t19434 check19434
theorem check19605 : FifthStrict.CornerKernel.rawCheck f19605 t19605 c19605.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19605 : StrictCut c19605 := physical c19605 f19605 t19605 check19605
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19048
  · exact area19109
  · exact area19158
  · exact area19197
  · exact area19248
  · exact area19255
  · exact area19434
  · exact area19605
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0536
