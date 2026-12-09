import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0996
def c2748 : Cut := ⟨2748,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f2748 : AnnotatedLeaf := [⟨⟨15467920317900134,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8975705618575587,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1096259303765498,[6, 2, 7, 10, 1, 11, 12, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10820412884209423,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨35697295913477292,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2748 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,2) (.branch (0,1) .done (.branch (2,1) .done (.branch (0,0) .done (.branch (1,1) .done .done)))) .done)) .done)
def c2824 : Cut := ⟨2824,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,10611356628042660),(-5439393586742557,0),(-8610882487532389,-8072702332061615),(-10878787173485114,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f2824 : AnnotatedLeaf := [⟨⟨3308293629777757,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25027054586065018,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2191410649965069,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13788925342427201,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27741909829692888,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2824 : CornerProof.Search := (.branch (1,3) (.branch (0,0) (.branch (0,3) .done (.branch (1,0) .done .done)) (.branch (2,1) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)) .done)
def c2903 : Cut := ⟨2903,[(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,10611356628042660),(13598483966856391,14278408165199210),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2903 : AnnotatedLeaf := [⟨⟨3913015370462856,[2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨11038686649592571,[0, 2, 7, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8998743800483799,[0, 2, 7, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3357319815321312,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44749828402067395,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t2903 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) (.branch (0,1) .done .done) (.branch (1,1) .done (.branch (1,3) .done .done)))) .done))
def c2913 : Cut := ⟨2913,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f2913 : AnnotatedLeaf := [⟨⟨9273678902017167,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2709147849834501,[0, 9, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨6579521625815939,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19786292801319592,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨33708952858940734,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t2913 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,0) (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done))) .done) .done))
def c3351 : Cut := ⟨3351,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3351 : AnnotatedLeaf := [⟨⟨11850490314270034,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5771065180496725,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨14473613286326266,[0, 6, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨13916327059796336,[6, 2, 7, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨26046098197038572,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t3351 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (0,1) .done (.branch (0,3) (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done))))
def c6271 : Cut := ⟨6271,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-8708081696706089),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6271 : AnnotatedLeaf := [⟨⟨10556658022794198,[2, 1, 6, 12, 9]⟩,.terminal⟩,⟨⟨5134681116818579,[2, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15515743790141602,[0, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22292332415242545,[8, 5, 10, 1, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18558178692931009,[2, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t6271 : CornerProof.Search := (.branch (0,0) .done (.branch (1,1) .done (.branch (1,0) (.branch (2,1) (.branch (2,3) .done (.branch (2,0) .done (.branch (0,3) .done .done))) .done) .done)))
def c7761 : Cut := ⟨7761,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f7761 : AnnotatedLeaf := [⟨⟨4297005389174579,[0, 6, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨19126253958901051,[0, 9, 6, 2, 7, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9331581502282284,[0, 6, 2, 7, 10, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11278593257627409,[0, 9, 6, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨28024159929942610,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t7761 : CornerProof.Search := (.branch (1,0) (.branch (0,0) (.branch (2,0) .done .done) .done) (.branch (0,0) (.branch (2,0) (.branch (2,3) .done .done) (.branch (2,3) .done .done)) .done))
def c9655 : Cut := ⟨9655,[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f9655 : AnnotatedLeaf := [⟨⟨1276410782850098,[0, 9, 6, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨212816339383497,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32110949970648086,[0, 9, 6, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7693704391407244,[0, 9, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨30763712553639010,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩]
def t9655 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done))))) .done)
def cuts : List Cut := [c2748,c2824,c2903,c2913,c3351,c6271,c7761,c9655]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2748,t2748,c2748.box),(f2824,t2824,c2824.box),(f2903,t2903,c2903.box),(f2913,t2913,c2913.box),(f3351,t3351,c3351.box),(f6271,t6271,c6271.box),(f7761,t7761,c7761.box),(f9655,t9655,c9655.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2748 : FifthStrict.CornerKernel.rawCheck f2748 t2748 c2748.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2748 : StrictCut c2748 := physical c2748 f2748 t2748 check2748
theorem check2824 : FifthStrict.CornerKernel.rawCheck f2824 t2824 c2824.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2824 : StrictCut c2824 := physical c2824 f2824 t2824 check2824
theorem check2903 : FifthStrict.CornerKernel.rawCheck f2903 t2903 c2903.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2903 : StrictCut c2903 := physical c2903 f2903 t2903 check2903
theorem check2913 : FifthStrict.CornerKernel.rawCheck f2913 t2913 c2913.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2913 : StrictCut c2913 := physical c2913 f2913 t2913 check2913
theorem check3351 : FifthStrict.CornerKernel.rawCheck f3351 t3351 c3351.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3351 : StrictCut c3351 := physical c3351 f3351 t3351 check3351
theorem check6271 : FifthStrict.CornerKernel.rawCheck f6271 t6271 c6271.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6271 : StrictCut c6271 := physical c6271 f6271 t6271 check6271
theorem check7761 : FifthStrict.CornerKernel.rawCheck f7761 t7761 c7761.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7761 : StrictCut c7761 := physical c7761 f7761 t7761 check7761
theorem check9655 : FifthStrict.CornerKernel.rawCheck f9655 t9655 c9655.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9655 : StrictCut c9655 := physical c9655 f9655 t9655 check9655
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2748
  · exact area2824
  · exact area2903
  · exact area2913
  · exact area3351
  · exact area6271
  · exact area7761
  · exact area9655
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0996
