import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0194
def c9006 : Cut := ⟨9006,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9006 : AnnotatedLeaf := [⟨⟨3779857335973859,[6, 2, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨4335742907546766,[6, 2, 10, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨12655930729589127,[6, 2, 7, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19221302412229211,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15434390133388825,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16630370519200145,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t9006 : CornerProof.Search := (.branch (1,3) .done .done)
def c9020 : Cut := ⟨9020,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-7534522176590841),(-12918559768513574,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f9020 : AnnotatedLeaf := [⟨⟨1055729573250143,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13676342269271966,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5589236416795705,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21298409810932870,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10384975905082440,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20052900062594809,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9020 : CornerProof.Search := (.branch (2,0) .done .done)
def c9047 : Cut := ⟨9047,[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f9047 : AnnotatedLeaf := [⟨⟨2380069106866668,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3188962005841862,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22931039782798702,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16097435795754427,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩,⟨⟨16273738390687387,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11186348955978887,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t9047 : CornerProof.Search := (.branch (0,3) .done .done)
def c9275 : Cut := ⟨9275,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(0,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f9275 : AnnotatedLeaf := [⟨⟨3315607331457419,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14349128676536569,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1818535010730538,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3364412011956901,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22258904969425944,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26951006037820561,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9275 : CornerProof.Search := (.branch (1,3) .done .done)
def c9343 : Cut := ⟨9343,[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f9343 : AnnotatedLeaf := [⟨⟨386999576184311,[9, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨18753516526131885,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21469993137683202,[6, 2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨21418753054620425,[0, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨581733566747148,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9446598176560962,[9, 6, 2, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t9343 : CornerProof.Search := (.branch (2,3) .done .done)
def c9386 : Cut := ⟨9386,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f9386 : AnnotatedLeaf := [⟨⟨21406559447150768,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9013313476696984,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨16365894832675493,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9313358343609516,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1951208675901061,[2, 7, 1, 11, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14007259261894111,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9386 : CornerProof.Search := (.branch (1,3) .done .done)
def c9514 : Cut := ⟨9514,[(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9514 : AnnotatedLeaf := [⟨⟨12737785490367089,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12718388450723810,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨449351156869869,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨32351433936477790,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3306919494766373,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10493715508723002,[0, 8, 5, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t9514 : CornerProof.Search := (.branch (0,3) .done .done)
def c9526 : Cut := ⟨9526,[(60720540704910780,61310060517579817),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9526 : AnnotatedLeaf := [⟨⟨12737785490367089,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12718388450723810,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨449351156869869,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32351433936477790,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3306919494766373,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10493715508723002,[0, 8, 5, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t9526 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c9006,c9020,c9047,c9275,c9343,c9386,c9514,c9526]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9006,t9006,c9006.box),(f9020,t9020,c9020.box),(f9047,t9047,c9047.box),(f9275,t9275,c9275.box),(f9343,t9343,c9343.box),(f9386,t9386,c9386.box),(f9514,t9514,c9514.box),(f9526,t9526,c9526.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9006 : FifthStrict.CornerKernel.rawCheck f9006 t9006 c9006.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9006 : StrictCut c9006 := physical c9006 f9006 t9006 check9006
theorem check9020 : FifthStrict.CornerKernel.rawCheck f9020 t9020 c9020.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9020 : StrictCut c9020 := physical c9020 f9020 t9020 check9020
theorem check9047 : FifthStrict.CornerKernel.rawCheck f9047 t9047 c9047.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9047 : StrictCut c9047 := physical c9047 f9047 t9047 check9047
theorem check9275 : FifthStrict.CornerKernel.rawCheck f9275 t9275 c9275.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9275 : StrictCut c9275 := physical c9275 f9275 t9275 check9275
theorem check9343 : FifthStrict.CornerKernel.rawCheck f9343 t9343 c9343.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9343 : StrictCut c9343 := physical c9343 f9343 t9343 check9343
theorem check9386 : FifthStrict.CornerKernel.rawCheck f9386 t9386 c9386.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9386 : StrictCut c9386 := physical c9386 f9386 t9386 check9386
theorem check9514 : FifthStrict.CornerKernel.rawCheck f9514 t9514 c9514.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9514 : StrictCut c9514 := physical c9514 f9514 t9514 check9514
theorem check9526 : FifthStrict.CornerKernel.rawCheck f9526 t9526 c9526.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9526 : StrictCut c9526 := physical c9526 f9526 t9526 check9526
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9006
  · exact area9020
  · exact area9047
  · exact area9275
  · exact area9343
  · exact area9386
  · exact area9514
  · exact area9526
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0194
