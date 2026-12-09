import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0402
def c30732 : Cut := ⟨30732,[(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f30732 : AnnotatedLeaf := [⟨⟨8210519974648931,[0, 9, 5, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22158448684944135,[0, 9, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15108034645258008,[0, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18300891288811065,[0, 9, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8279699444265796,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t30732 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c30764 : Cut := ⟨30764,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,14148475504056880),(-5205903923629578,-4079545190056918),(10763603109415485,11313267083648085),(0,1289598187250168),(11839963420357033,12805803955291030),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f30764 : AnnotatedLeaf := [⟨⟨7412602464273525,[0, 2, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33212966709390181,[4, 0, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11358806485632544,[4, 0, 10, 1, 6]⟩,.terminal⟩,⟨⟨9878548154475809,[0, 5, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10194670224155874,[9, 1, 6, 4, 7]⟩,.terminal⟩]
def t30764 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c30772 : Cut := ⟨30772,[(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f30772 : AnnotatedLeaf := [⟨⟨14600739599570988,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21554576935638307,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20313053629575206,[0, 9, 8, 10, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5147670218719856,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10441553654423576,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t30772 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done .done))
def c30938 : Cut := ⟨30938,[(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,11465205564708638),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]⟩
def f30938 : AnnotatedLeaf := [⟨⟨16668742052754841,[2, 5, 12, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17186984881279880,[2, 1, 9, 4, 7, 11]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13267189103471041,[2, 5, 12, 1, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18564679603514603,[2, 3, 12, 1, 4, 7, 11]⟩,(.cut 3 5 true (.side 4 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨6369998396907568,[0, 1, 6, 4, 7, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t30938 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c31013 : Cut := ⟨31013,[(60131020892241743,61310060517579817),(330720614907329582,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f31013 : AnnotatedLeaf := [⟨⟨10593230771997324,[2, 7, 1, 8, 5, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨6336847063084475,[12, 0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨3289429164541,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨33568848579152963,[2, 1, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨21555378194528631,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t31013 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c31025 : Cut := ⟨31025,[(60131020892241743,61310060517579817),(334257733783343802,337794852659358022),(2652839157010665,3537118876014220),(-1359848396685640,-1019886297514230),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f31025 : AnnotatedLeaf := [⟨⟨23592372828732719,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨9817218917505264,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14504756650527053,[2, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨105912845790331,[2, 7, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24037332795372566,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31025 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c31132 : Cut := ⟨31132,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f31132 : AnnotatedLeaf := [⟨⟨753146621402769,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8662809567696722,[2, 7, 1, 11, 4, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4434183448557216,[2, 1, 11, 4, 12, 9, 0, 6]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨23779367329292725,[2, 1, 11, 5, 9, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34428087070978502,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t31132 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c31191 : Cut := ⟨31191,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-4305441243766195,0)]⟩
def f31191 : AnnotatedLeaf := [⟨⟨16174978774216035,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨13099968791814891,[0, 9, 7, 1, 4]⟩,.terminal⟩,⟨⟨5241853390479359,[0, 9, 7, 1, 3, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24909806817411951,[2, 1, 5, 0]⟩,.terminal⟩,⟨⟨12630986264005697,[0, 6, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31191 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c30732,c30764,c30772,c30938,c31013,c31025,c31132,c31191]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30732,t30732,c30732.box),(f30764,t30764,c30764.box),(f30772,t30772,c30772.box),(f30938,t30938,c30938.box),(f31013,t31013,c31013.box),(f31025,t31025,c31025.box),(f31132,t31132,c31132.box),(f31191,t31191,c31191.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30732 : FifthStrict.CornerKernel.rawCheck f30732 t30732 c30732.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30732 : StrictCut c30732 := physical c30732 f30732 t30732 check30732
theorem check30764 : FifthStrict.CornerKernel.rawCheck f30764 t30764 c30764.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30764 : StrictCut c30764 := physical c30764 f30764 t30764 check30764
theorem check30772 : FifthStrict.CornerKernel.rawCheck f30772 t30772 c30772.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30772 : StrictCut c30772 := physical c30772 f30772 t30772 check30772
theorem check30938 : FifthStrict.CornerKernel.rawCheck f30938 t30938 c30938.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30938 : StrictCut c30938 := physical c30938 f30938 t30938 check30938
theorem check31013 : FifthStrict.CornerKernel.rawCheck f31013 t31013 c31013.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31013 : StrictCut c31013 := physical c31013 f31013 t31013 check31013
theorem check31025 : FifthStrict.CornerKernel.rawCheck f31025 t31025 c31025.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31025 : StrictCut c31025 := physical c31025 f31025 t31025 check31025
theorem check31132 : FifthStrict.CornerKernel.rawCheck f31132 t31132 c31132.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31132 : StrictCut c31132 := physical c31132 f31132 t31132 check31132
theorem check31191 : FifthStrict.CornerKernel.rawCheck f31191 t31191 c31191.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31191 : StrictCut c31191 := physical c31191 f31191 t31191 check31191
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30732
  · exact area30764
  · exact area30772
  · exact area30938
  · exact area31013
  · exact area31025
  · exact area31132
  · exact area31191
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0402
