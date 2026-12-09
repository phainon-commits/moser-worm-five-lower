import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0979
def c27544 : Cut := ⟨27544,[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27544 : AnnotatedLeaf := [⟨⟨38947626342553346,[0, 9, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33109967695374589,[0, 9, 8, 2, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27544 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) (.branch (0,0) (.branch (2,1) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (1,1) .done .done)))) .done) .done))
def c29138 : Cut := ⟨29138,[(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-8159090380113836,0),(0,2152720621883097),(-10878787173485114,-892838986414171),(730331097460134,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]⟩
def f29138 : AnnotatedLeaf := [⟨⟨39085871863134061,[9, 8, 10, 1, 6, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32971722174793874,[9, 2, 3, 1, 11, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t29138 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (0,1) .done (.branch (2,0) (.branch (1,3) (.branch (1,0) (.branch (0,3) .done .done) .done) .done) .done)) .done))
def c30983 : Cut := ⟨30983,[(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1173186982354073),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]⟩
def f30983 : AnnotatedLeaf := [⟨⟨37906335669996523,[2, 1, 9, 10, 11, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34151258367931412,[10, 0, 8, 2, 1, 9, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t30983 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (1,1) (.branch (1,3) (.branch (0,1) .done (.branch (2,0) .done .done)) .done) .done) .done) .done))
def c31712 : Cut := ⟨31712,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f31712 : AnnotatedLeaf := [⟨⟨34345039180640316,[0, 6, 2, 10, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37712554857287619,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t31712 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (1,1) (.branch (1,3) (.branch (2,0) .done .done) .done) .done) .done) .done)) .done)
def c32228 : Cut := ⟨32228,[(56593902016227524,66026219018932111),(0,28296951008113761),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-4163760881792880,-2152720621883098),(-21757574346970227,-10878787173485114),(-8349399169711616,-324051647299846),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f32228 : AnnotatedLeaf := [⟨⟨36626075858703295,[4, 0, 2, 1, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35431518179224640,[11, 5, 6, 12, 1, 10]⟩,.terminal⟩]
def t32228 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (2,1) (.branch (0,1) .done (.branch (1,1) .done (.branch (0,0) .done (.branch (0,3) .done .done)))) .done) .done))
def c32645 : Cut := ⟨32645,[(0,2358079250676146),(141484755040568805,148558992792597245),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]⟩
def f32645 : AnnotatedLeaf := [⟨⟨56953258613375052,[0, 8, 10, 11, 6, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨15104335424552883,[0, 9, 8, 3, 11, 6, 7]⟩,(.rotate 6 .terminal)⟩]
def t32645 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (0,0) .done .done)))) .done)) .done)
def c33921 : Cut := ⟨33921,[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195)]⟩
def f33921 : AnnotatedLeaf := [⟨⟨40245326397446762,[0, 9, 6, 2, 7, 10, 11, 1, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨31812267640481173,[0, 9, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t33921 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,1) .done .done))) .done) .done)) .done)
def c34131 : Cut := ⟨34131,[(66026219018932111,68384298269608258),(86659412462348393,87543692181351948),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8879972565267777,-8610882487532389),(6459279884256785,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f34131 : AnnotatedLeaf := [⟨⟨67660429313616576,[2, 10, 3, 1, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4397164724311359,[5, 10, 3, 1, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t34131 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (0,0) (.branch (2,1) .done (.branch (1,0) .done .done)) .done)) .done) .done))
def cuts : List Cut := [c27544,c29138,c30983,c31712,c32228,c32645,c33921,c34131]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27544,t27544,c27544.box),(f29138,t29138,c29138.box),(f30983,t30983,c30983.box),(f31712,t31712,c31712.box),(f32228,t32228,c32228.box),(f32645,t32645,c32645.box),(f33921,t33921,c33921.box),(f34131,t34131,c34131.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27544 : FifthStrict.CornerKernel.rawCheck f27544 t27544 c27544.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27544 : StrictCut c27544 := physical c27544 f27544 t27544 check27544
theorem check29138 : FifthStrict.CornerKernel.rawCheck f29138 t29138 c29138.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29138 : StrictCut c29138 := physical c29138 f29138 t29138 check29138
theorem check30983 : FifthStrict.CornerKernel.rawCheck f30983 t30983 c30983.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30983 : StrictCut c30983 := physical c30983 f30983 t30983 check30983
theorem check31712 : FifthStrict.CornerKernel.rawCheck f31712 t31712 c31712.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31712 : StrictCut c31712 := physical c31712 f31712 t31712 check31712
theorem check32228 : FifthStrict.CornerKernel.rawCheck f32228 t32228 c32228.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32228 : StrictCut c32228 := physical c32228 f32228 t32228 check32228
theorem check32645 : FifthStrict.CornerKernel.rawCheck f32645 t32645 c32645.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32645 : StrictCut c32645 := physical c32645 f32645 t32645 check32645
theorem check33921 : FifthStrict.CornerKernel.rawCheck f33921 t33921 c33921.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33921 : StrictCut c33921 := physical c33921 f33921 t33921 check33921
theorem check34131 : FifthStrict.CornerKernel.rawCheck f34131 t34131 c34131.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34131 : StrictCut c34131 := physical c34131 f34131 t34131 check34131
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27544
  · exact area29138
  · exact area30983
  · exact area31712
  · exact area32228
  · exact area32645
  · exact area33921
  · exact area34131
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0979
