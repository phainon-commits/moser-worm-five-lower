import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0269
def c11465 : Cut := ⟨11465,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f11465 : AnnotatedLeaf := [⟨⟨1106662186559160,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨22463589825495043,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨48487342025873732,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t11465 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c11466 : Cut := ⟨11466,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f11466 : AnnotatedLeaf := [⟨⟨56806961752775142,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6788818737575399,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8461813547577393,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t11466 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c11606 : Cut := ⟨11606,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f11606 : AnnotatedLeaf := [⟨⟨40990792255785841,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10938801133313135,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20128000648828958,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t11606 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c11665 : Cut := ⟨11665,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f11665 : AnnotatedLeaf := [⟨⟨20730980201736388,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16694837278116208,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34631776558075338,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11665 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c11676 : Cut := ⟨11676,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f11676 : AnnotatedLeaf := [⟨⟨31301153037906984,[2, 7, 10, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨19222954457466416,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨21533486542554534,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t11676 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c11753 : Cut := ⟨11753,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f11753 : AnnotatedLeaf := [⟨⟨39511051587864933,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨27794879367070169,[0, 9, 5, 11, 1, 7]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4751663082992833,[0, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t11753 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c11757 : Cut := ⟨11757,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f11757 : AnnotatedLeaf := [⟨⟨39511051587864933,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨27794879367070169,[0, 9, 5, 11, 1, 7]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4751663082992833,[0, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t11757 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c11764 : Cut := ⟨11764,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f11764 : AnnotatedLeaf := [⟨⟨1684547877784683,[0, 9, 5, 6, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23002879091453249,[0, 2, 5, 11, 7]⟩,.terminal⟩,⟨⟨47370167068690002,[0, 9, 5, 11, 7]⟩,.terminal⟩]
def t11764 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
def cuts : List Cut := [c11465,c11466,c11606,c11665,c11676,c11753,c11757,c11764]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11465,t11465,c11465.box),(f11466,t11466,c11466.box),(f11606,t11606,c11606.box),(f11665,t11665,c11665.box),(f11676,t11676,c11676.box),(f11753,t11753,c11753.box),(f11757,t11757,c11757.box),(f11764,t11764,c11764.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11465 : FifthStrict.CornerKernel.rawCheck f11465 t11465 c11465.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11465 : StrictCut c11465 := physical c11465 f11465 t11465 check11465
theorem check11466 : FifthStrict.CornerKernel.rawCheck f11466 t11466 c11466.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11466 : StrictCut c11466 := physical c11466 f11466 t11466 check11466
theorem check11606 : FifthStrict.CornerKernel.rawCheck f11606 t11606 c11606.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11606 : StrictCut c11606 := physical c11606 f11606 t11606 check11606
theorem check11665 : FifthStrict.CornerKernel.rawCheck f11665 t11665 c11665.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11665 : StrictCut c11665 := physical c11665 f11665 t11665 check11665
theorem check11676 : FifthStrict.CornerKernel.rawCheck f11676 t11676 c11676.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11676 : StrictCut c11676 := physical c11676 f11676 t11676 check11676
theorem check11753 : FifthStrict.CornerKernel.rawCheck f11753 t11753 c11753.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11753 : StrictCut c11753 := physical c11753 f11753 t11753 check11753
theorem check11757 : FifthStrict.CornerKernel.rawCheck f11757 t11757 c11757.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11757 : StrictCut c11757 := physical c11757 f11757 t11757 check11757
theorem check11764 : FifthStrict.CornerKernel.rawCheck f11764 t11764 c11764.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11764 : StrictCut c11764 := physical c11764 f11764 t11764 check11764
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11465
  · exact area11466
  · exact area11606
  · exact area11665
  · exact area11676
  · exact area11753
  · exact area11757
  · exact area11764
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0269
