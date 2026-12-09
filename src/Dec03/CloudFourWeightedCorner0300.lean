import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0300
def c33816 : Cut := ⟨33816,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,14148475504056880),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33816 : AnnotatedLeaf := [⟨⟨7598231970417067,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨25766210937354947,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38693151130155920,[0, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33816 : CornerProof.Search := (.branch (1,1) (.branch (0,3) .done .done) .done)
def c33848 : Cut := ⟨33848,[(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,14148475504056880),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33848 : AnnotatedLeaf := [⟨⟨8690957128734424,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32448750174441619,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30917886734751891,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33848 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done .done) .done)
def c33928 : Cut := ⟨33928,[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-12398525786877377,-11839963420357035),(5439393586742556,10669580919562917),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195)]⟩
def f33928 : AnnotatedLeaf := [⟨⟨7254649472541211,[0, 9, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27895342208793036,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36907602356593688,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33928 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c33960 : Cut := ⟨33960,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-4305441243766195),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f33960 : AnnotatedLeaf := [⟨⟨11615073614919699,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨30570422453145504,[0, 2, 10, 11, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨29872097969862731,[0, 6, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩]
def t33960 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c33976 : Cut := ⟨33976,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]⟩
def f33976 : AnnotatedLeaf := [⟨⟨28422724865662472,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23899581638044964,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19735287534220498,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33976 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c34015 : Cut := ⟨34015,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-11273624598288119,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-4305441243766195,-2152720621883098)]⟩
def f34015 : AnnotatedLeaf := [⟨⟨21828330847261874,[2, 7, 10, 11, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21697666001877397,[0, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28531597188788663,[0, 6, 2, 7, 10, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t34015 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c34044 : Cut := ⟨34044,[(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]⟩
def f34044 : AnnotatedLeaf := [⟨⟨87717366547032,[0, 2, 5, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23264995002892082,[0, 5, 1, 4, 8]⟩,.terminal⟩,⟨⟨48704881668488821,[7, 0, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t34044 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done .done) .done)
def c34070 : Cut := ⟨34070,[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5408644449638751),(-8159090380113836,0),(2152720621883097,4305441243766194)]⟩
def f34070 : AnnotatedLeaf := [⟨⟨46570892897092340,[4, 0, 2, 1, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨17572714154524627,[2, 1, 10, 5, 6]⟩,.terminal⟩,⟨⟨7913986986310968,[2, 7, 1, 8, 10, 11]⟩,(.rotate 5 .terminal)⟩]
def t34070 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done .done) .done)
def cuts : List Cut := [c33816,c33848,c33928,c33960,c33976,c34015,c34044,c34070]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33816,t33816,c33816.box),(f33848,t33848,c33848.box),(f33928,t33928,c33928.box),(f33960,t33960,c33960.box),(f33976,t33976,c33976.box),(f34015,t34015,c34015.box),(f34044,t34044,c34044.box),(f34070,t34070,c34070.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33816 : FifthStrict.CornerKernel.rawCheck f33816 t33816 c33816.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33816 : StrictCut c33816 := physical c33816 f33816 t33816 check33816
theorem check33848 : FifthStrict.CornerKernel.rawCheck f33848 t33848 c33848.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33848 : StrictCut c33848 := physical c33848 f33848 t33848 check33848
theorem check33928 : FifthStrict.CornerKernel.rawCheck f33928 t33928 c33928.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33928 : StrictCut c33928 := physical c33928 f33928 t33928 check33928
theorem check33960 : FifthStrict.CornerKernel.rawCheck f33960 t33960 c33960.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33960 : StrictCut c33960 := physical c33960 f33960 t33960 check33960
theorem check33976 : FifthStrict.CornerKernel.rawCheck f33976 t33976 c33976.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33976 : StrictCut c33976 := physical c33976 f33976 t33976 check33976
theorem check34015 : FifthStrict.CornerKernel.rawCheck f34015 t34015 c34015.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34015 : StrictCut c34015 := physical c34015 f34015 t34015 check34015
theorem check34044 : FifthStrict.CornerKernel.rawCheck f34044 t34044 c34044.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34044 : StrictCut c34044 := physical c34044 f34044 t34044 check34044
theorem check34070 : FifthStrict.CornerKernel.rawCheck f34070 t34070 c34070.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34070 : StrictCut c34070 := physical c34070 f34070 t34070 check34070
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33816
  · exact area33848
  · exact area33928
  · exact area33960
  · exact area33976
  · exact area34015
  · exact area34044
  · exact area34070
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0300
