import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0072
def c318 : Cut := ⟨318,[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-20804258142455963,-16318180760227671),(10905841197166653,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15361359674339402),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f318 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩]
def t318 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done))
def c327 : Cut := ⟨327,[(60131020892241743,61310060517579817),(77816615272312842,84890853024341283),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-5451213914468538),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f327 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t327 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (2,3) .done .done) .done))
def c331 : Cut := ⟨331,[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,-1557940667447411),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f331 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 3, 7, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t331 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done (.branch (0,1) .done .done)))
def c340 : Cut := ⟨340,[(56593902016227524,61310060517579817),(90196531338362613,91965090776369723),(0,3537118876014220),(15638256561884849,16318180760227669),(-6727251943384680,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f340 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t340 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)
def c391 : Cut := ⟨391,[(63668139768255964,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8235577714745245,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-3229080932824647,-2152720621883098)]⟩
def f391 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩]
def t391 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)
def c392 : Cut := ⟨392,[(63668139768255964,66026219018932111),(91965090776369723,95502209652383943),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8571923108163902,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-3229080932824647,-2152720621883098)]⟩
def f392 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩]
def t392 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)
def c398 : Cut := ⟨398,[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(9518938776799473,10878787173485113),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-452975653400626)]⟩
def f398 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t398 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
def c401 : Cut := ⟨401,[(66026219018932111,70742377520284405),(85775132743344838,86659412462348393),(0,3537118876014220),(16318180760227669,19037877553598947),(-9418152720738551,-9149062643003164),(6629260933842490,6799241983428195),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f401 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t401 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)
def cuts : List Cut := [c318,c327,c331,c340,c391,c392,c398,c401]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f318,t318,c318.box),(f327,t327,c327.box),(f331,t331,c331.box),(f340,t340,c340.box),(f391,t391,c391.box),(f392,t392,c392.box),(f398,t398,c398.box),(f401,t401,c401.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check318 : FifthStrict.CornerKernel.rawCheck f318 t318 c318.box = true := check_of_batch batchCheckOK 0 rfl
theorem area318 : StrictCut c318 := physical c318 f318 t318 check318
theorem check327 : FifthStrict.CornerKernel.rawCheck f327 t327 c327.box = true := check_of_batch batchCheckOK 1 rfl
theorem area327 : StrictCut c327 := physical c327 f327 t327 check327
theorem check331 : FifthStrict.CornerKernel.rawCheck f331 t331 c331.box = true := check_of_batch batchCheckOK 2 rfl
theorem area331 : StrictCut c331 := physical c331 f331 t331 check331
theorem check340 : FifthStrict.CornerKernel.rawCheck f340 t340 c340.box = true := check_of_batch batchCheckOK 3 rfl
theorem area340 : StrictCut c340 := physical c340 f340 t340 check340
theorem check391 : FifthStrict.CornerKernel.rawCheck f391 t391 c391.box = true := check_of_batch batchCheckOK 4 rfl
theorem area391 : StrictCut c391 := physical c391 f391 t391 check391
theorem check392 : FifthStrict.CornerKernel.rawCheck f392 t392 c392.box = true := check_of_batch batchCheckOK 5 rfl
theorem area392 : StrictCut c392 := physical c392 f392 t392 check392
theorem check398 : FifthStrict.CornerKernel.rawCheck f398 t398 c398.box = true := check_of_batch batchCheckOK 6 rfl
theorem area398 : StrictCut c398 := physical c398 f398 t398 check398
theorem check401 : FifthStrict.CornerKernel.rawCheck f401 t401 c401.box = true := check_of_batch batchCheckOK 7 rfl
theorem area401 : StrictCut c401 := physical c401 f401 t401 check401
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area318
  · exact area327
  · exact area331
  · exact area340
  · exact area391
  · exact area392
  · exact area398
  · exact area401
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0072
