import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0827
def c33635 : Cut := ⟨33635,[(7074237752028440,9432317002704587),(438602740625763297,442139859501777517),(0,10611356628042660),(-21757574346970227,-19037877553598949),(12916323731298582,14623923698107128),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,6458161865649291)]⟩
def f33635 : AnnotatedLeaf := [⟨⟨16500619923807785,[0, 1, 11, 4, 8, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24037297126863517,[4, 2, 0, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31519676987256632,[0, 6, 10, 1, 4, 8, 12]⟩,(.cut 1 6 true (.side 10 true) (.cut 2 4 true (.side 4 true) .terminal .terminal) .terminal)⟩]
def t33635 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,1) (.branch (2,3) .done .done) .done))) .done)
def c33806 : Cut := ⟨33806,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,14148475504056880),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33806 : AnnotatedLeaf := [⟨⟨30370217922100901,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3454576742627838,[0, 6, 2, 1, 11, 3, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38232799373199195,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33806 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (0,3) (.branch (1,3) (.branch (2,0) .done .done) .done) .done) .done))
def c33817 : Cut := ⟨33817,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def f33817 : AnnotatedLeaf := [⟨⟨38793972242236344,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11277824763386995,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨21985797032304596,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t33817 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (2,0) .done .done)))))
def c34129 : Cut := ⟨34129,[(66026219018932111,68384298269608258),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f34129 : AnnotatedLeaf := [⟨⟨8606851009261154,[4, 5, 6, 1, 11, 7, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨11437780300302614,[4, 9, 2, 10, 1, 7, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨52012962728364167,[4, 0, 5, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t34129 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)) .done)
def c34230 : Cut := ⟨34230,[(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-5435482300538178,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f34230 : AnnotatedLeaf := [⟨⟨27086857661012147,[2, 8, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3819300218018483,[2, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨41151436158897305,[2, 5, 10, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t34230 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done))
def c34635 : Cut := ⟨34635,[(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]⟩
def f34635 : AnnotatedLeaf := [⟨⟨46405680712120761,[0, 11, 7, 2, 9, 1, 6]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23272694933275787,[0, 11, 7, 8, 9, 1, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2379218392531387,[0, 11, 7, 2, 9, 1, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩]
def t34635 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done))))
def c34818 : Cut := ⟨34818,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34818 : AnnotatedLeaf := [⟨⟨22125861863019580,[9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23433310229522417,[9, 2, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨26498421945385937,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t34818 : CornerProof.Search := (.branch (1,3) (.branch (2,3) (.branch (2,0) .done (.branch (1,0) (.branch (2,1) .done .done) .done)) .done) .done)
def c35134 : Cut := ⟨35134,[(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2421810699618486,-2152720621883098)]⟩
def f35134 : AnnotatedLeaf := [⟨⟨32315449350470131,[2, 7, 10, 1, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15117809618177223,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨24624335069280580,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t35134 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (0,0) .done .done)))) .done)
def cuts : List Cut := [c33635,c33806,c33817,c34129,c34230,c34635,c34818,c35134]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33635,t33635,c33635.box),(f33806,t33806,c33806.box),(f33817,t33817,c33817.box),(f34129,t34129,c34129.box),(f34230,t34230,c34230.box),(f34635,t34635,c34635.box),(f34818,t34818,c34818.box),(f35134,t35134,c35134.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33635 : FifthStrict.CornerKernel.rawCheck f33635 t33635 c33635.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33635 : StrictCut c33635 := physical c33635 f33635 t33635 check33635
theorem check33806 : FifthStrict.CornerKernel.rawCheck f33806 t33806 c33806.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33806 : StrictCut c33806 := physical c33806 f33806 t33806 check33806
theorem check33817 : FifthStrict.CornerKernel.rawCheck f33817 t33817 c33817.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33817 : StrictCut c33817 := physical c33817 f33817 t33817 check33817
theorem check34129 : FifthStrict.CornerKernel.rawCheck f34129 t34129 c34129.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34129 : StrictCut c34129 := physical c34129 f34129 t34129 check34129
theorem check34230 : FifthStrict.CornerKernel.rawCheck f34230 t34230 c34230.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34230 : StrictCut c34230 := physical c34230 f34230 t34230 check34230
theorem check34635 : FifthStrict.CornerKernel.rawCheck f34635 t34635 c34635.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34635 : StrictCut c34635 := physical c34635 f34635 t34635 check34635
theorem check34818 : FifthStrict.CornerKernel.rawCheck f34818 t34818 c34818.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34818 : StrictCut c34818 := physical c34818 f34818 t34818 check34818
theorem check35134 : FifthStrict.CornerKernel.rawCheck f35134 t35134 c35134.box = true := check_of_batch batchCheckOK 7 rfl
theorem area35134 : StrictCut c35134 := physical c35134 f35134 t35134 check35134
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33635
  · exact area33806
  · exact area33817
  · exact area34129
  · exact area34230
  · exact area34635
  · exact area34818
  · exact area35134
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0827
