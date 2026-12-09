import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0095
def c9136 : Cut := ⟨9136,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f9136 : AnnotatedLeaf := [⟨⟨12390416929647506,[0, 9, 2, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18551717936991975,[0, 9, 2, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11110577070012331,[0, 8, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30004882101276123,[0, 9, 8, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t9136 : CornerProof.Search := (.branch (0,0) .done .done)
def c9544 : Cut := ⟨9544,[(62489100142917890,63668139768255964),(90196531338362613,91965090776369723),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(4079545190056917,4419507289228326),(-2152720621883098,-1076360310941549)]⟩
def f9544 : AnnotatedLeaf := [⟨⟨11351600703518344,[0, 8, 5, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨14771651478888423,[0, 9, 2, 10, 1, 3, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨28920625329971302,[0, 2, 10, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17013716525549864,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩]
def t9544 : CornerProof.Search := (.branch (1,0) .done .done)
def c9559 : Cut := ⟨9559,[(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f9559 : AnnotatedLeaf := [⟨⟨26939621802653697,[0, 2, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14279405676487876,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14267024020104339,[0, 9, 8, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16571542538682022,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t9559 : CornerProof.Search := (.branch (1,1) .done .done)
def c9605 : Cut := ⟨9605,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9605 : AnnotatedLeaf := [⟨⟨16294675068649339,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25726751190053461,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4424041774541942,[0, 6, 2, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25612126004683192,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t9605 : CornerProof.Search := (.branch (2,1) .done .done)
def c9710 : Cut := ⟨9710,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-319441402433299)]⟩
def f9710 : AnnotatedLeaf := [⟨⟨6612328727805467,[9, 6, 2, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨22560208826921551,[4, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20862277764253797,[2, 7, 1, 5, 4, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22022778718947118,[6, 2, 7, 10, 1, 12, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t9710 : CornerProof.Search := (.branch (2,3) .done .done)
def c9755 : Cut := ⟨9755,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f9755 : AnnotatedLeaf := [⟨⟨3730795117853427,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9594981984450030,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨8025560884947714,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨50706256050676762,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9755 : CornerProof.Search := (.branch (1,0) .done .done)
def c9845 : Cut := ⟨9845,[(68384298269608258,70742377520284405),(342879461043628464,343100530973379353),(1768559438007110,3537118876014220),(-11558711371827934,-10878787173485114),(-6592706904516986,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f9845 : AnnotatedLeaf := [⟨⟨16763189781325867,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24550628412652466,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨6552578636334233,[0, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24191197207615368,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t9845 : CornerProof.Search := (.branch (2,0) .done .done)
def c9934 : Cut := ⟨9934,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f9934 : AnnotatedLeaf := [⟨⟨2249561993044806,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨13509507537968734,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3500897309630457,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨52797627197283937,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t9934 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c9136,c9544,c9559,c9605,c9710,c9755,c9845,c9934]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9136,t9136,c9136.box),(f9544,t9544,c9544.box),(f9559,t9559,c9559.box),(f9605,t9605,c9605.box),(f9710,t9710,c9710.box),(f9755,t9755,c9755.box),(f9845,t9845,c9845.box),(f9934,t9934,c9934.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9136 : FifthStrict.CornerKernel.rawCheck f9136 t9136 c9136.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9136 : StrictCut c9136 := physical c9136 f9136 t9136 check9136
theorem check9544 : FifthStrict.CornerKernel.rawCheck f9544 t9544 c9544.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9544 : StrictCut c9544 := physical c9544 f9544 t9544 check9544
theorem check9559 : FifthStrict.CornerKernel.rawCheck f9559 t9559 c9559.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9559 : StrictCut c9559 := physical c9559 f9559 t9559 check9559
theorem check9605 : FifthStrict.CornerKernel.rawCheck f9605 t9605 c9605.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9605 : StrictCut c9605 := physical c9605 f9605 t9605 check9605
theorem check9710 : FifthStrict.CornerKernel.rawCheck f9710 t9710 c9710.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9710 : StrictCut c9710 := physical c9710 f9710 t9710 check9710
theorem check9755 : FifthStrict.CornerKernel.rawCheck f9755 t9755 c9755.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9755 : StrictCut c9755 := physical c9755 f9755 t9755 check9755
theorem check9845 : FifthStrict.CornerKernel.rawCheck f9845 t9845 c9845.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9845 : StrictCut c9845 := physical c9845 f9845 t9845 check9845
theorem check9934 : FifthStrict.CornerKernel.rawCheck f9934 t9934 c9934.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9934 : StrictCut c9934 := physical c9934 f9934 t9934 check9934
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9136
  · exact area9544
  · exact area9559
  · exact area9605
  · exact area9710
  · exact area9755
  · exact area9845
  · exact area9934
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0095
