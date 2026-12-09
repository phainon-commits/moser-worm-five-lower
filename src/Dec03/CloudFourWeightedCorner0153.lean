import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0153
def c11893 : Cut := ⟨11893,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f11893 : AnnotatedLeaf := [⟨⟨19012480945650355,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11140939989553032,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3556705703596756,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1489088124623784,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36858379274504006,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11893 : CornerProof.Search := (.branch (2,0) .done .done)
def c11895 : Cut := ⟨11895,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f11895 : AnnotatedLeaf := [⟨⟨5145787420699451,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13969459577481871,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8510706642695867,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12477796333600704,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31953844063450040,[0, 2, 1, 4, 12]⟩,.terminal⟩]
def t11895 : CornerProof.Search := (.branch (2,1) .done .done)
def c11946 : Cut := ⟨11946,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f11946 : AnnotatedLeaf := [⟨⟨9818799140542516,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨20773217964729838,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨15090334994319284,[0, 9, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨15612156274503597,[2, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10763085663832699,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11946 : CornerProof.Search := (.branch (1,0) .done .done)
def c12226 : Cut := ⟨12226,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9111462269858231),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f12226 : AnnotatedLeaf := [⟨⟨16179437681960123,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13193914083114653,[6, 2, 7, 1, 11, 4, 0, 9]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16849123234780492,[2, 7, 10, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5060207575767747,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20774911462304918,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t12226 : CornerProof.Search := (.branch (1,0) .done .done)
def c12326 : Cut := ⟨12326,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12326 : AnnotatedLeaf := [⟨⟨4903946359640858,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10781376042927346,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36702143241676651,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6557215116717588,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨13112913276965490,[0, 6, 2, 7, 10, 1, 5]⟩,.terminal⟩]
def t12326 : CornerProof.Search := (.branch (2,0) .done .done)
def c12338 : Cut := ⟨12338,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f12338 : AnnotatedLeaf := [⟨⟨28555561699599830,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6547659054769060,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5207781600415018,[0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27146828314226153,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4599763368917872,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t12338 : CornerProof.Search := (.branch (0,3) .done .done)
def c12353 : Cut := ⟨12353,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12353 : AnnotatedLeaf := [⟨⟨6389344485442466,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14834840022851032,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2774075344942376,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12632339709163525,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨35426994475528533,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12353 : CornerProof.Search := (.branch (1,3) .done .done)
def c12356 : Cut := ⟨12356,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,10611356628042660),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f12356 : AnnotatedLeaf := [⟨⟨29706045279627592,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14297285111123725,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11018422396824443,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7282996785920543,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9752844464431630,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t12356 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c11893,c11895,c11946,c12226,c12326,c12338,c12353,c12356]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11893,t11893,c11893.box),(f11895,t11895,c11895.box),(f11946,t11946,c11946.box),(f12226,t12226,c12226.box),(f12326,t12326,c12326.box),(f12338,t12338,c12338.box),(f12353,t12353,c12353.box),(f12356,t12356,c12356.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11893 : FifthStrict.CornerKernel.rawCheck f11893 t11893 c11893.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11893 : StrictCut c11893 := physical c11893 f11893 t11893 check11893
theorem check11895 : FifthStrict.CornerKernel.rawCheck f11895 t11895 c11895.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11895 : StrictCut c11895 := physical c11895 f11895 t11895 check11895
theorem check11946 : FifthStrict.CornerKernel.rawCheck f11946 t11946 c11946.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11946 : StrictCut c11946 := physical c11946 f11946 t11946 check11946
theorem check12226 : FifthStrict.CornerKernel.rawCheck f12226 t12226 c12226.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12226 : StrictCut c12226 := physical c12226 f12226 t12226 check12226
theorem check12326 : FifthStrict.CornerKernel.rawCheck f12326 t12326 c12326.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12326 : StrictCut c12326 := physical c12326 f12326 t12326 check12326
theorem check12338 : FifthStrict.CornerKernel.rawCheck f12338 t12338 c12338.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12338 : StrictCut c12338 := physical c12338 f12338 t12338 check12338
theorem check12353 : FifthStrict.CornerKernel.rawCheck f12353 t12353 c12353.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12353 : StrictCut c12353 := physical c12353 f12353 t12353 check12353
theorem check12356 : FifthStrict.CornerKernel.rawCheck f12356 t12356 c12356.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12356 : StrictCut c12356 := physical c12356 f12356 t12356 check12356
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11893
  · exact area11895
  · exact area11946
  · exact area12226
  · exact area12326
  · exact area12338
  · exact area12353
  · exact area12356
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0153
