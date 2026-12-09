import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0864
def c11398 : Cut := ⟨11398,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8471474822075031,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f11398 : AnnotatedLeaf := [⟨⟨6697362669550528,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23544787218609170,[0, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨21099510963492234,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7562701019315311,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨13153232166960690,[0, 2, 7, 1, 8, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t11398 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done (.branch (0,1) (.branch (0,0) .done (.branch (1,1) .done .done)) .done)) .done)
def c11573 : Cut := ⟨11573,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f11573 : AnnotatedLeaf := [⟨⟨20216451437784560,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4981356973206033,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4738335891598666,[0, 9, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4105790551495157,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38015659183843517,[0, 9, 6, 2, 7, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t11573 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (2,0) .done (.branch (1,1) (.branch (2,3) .done .done) .done)) .done))
def c11765 : Cut := ⟨11765,[(62489100142917890,63668139768255964),(84890853024341283,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4419507289228326,4759469388399736),(-2152720621883098,-1076360310941549)]⟩
def f11765 : AnnotatedLeaf := [⟨⟨6982703543164022,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨821225916495088,[0, 5, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11953809675089563,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43090669195941516,[2, 10, 1, 11, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨9209185707237744,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t11765 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done .done)) .done)) .done)
def c11894 : Cut := ⟨11894,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f11894 : AnnotatedLeaf := [⟨⟨19012480945650355,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11140939989553032,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3556705703596756,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1489088124623784,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36858379274504006,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11894 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done (.branch (2,1) (.branch (1,3) .done .done) .done))) .done)
def c11896 : Cut := ⟨11896,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f11896 : AnnotatedLeaf := [⟨⟨19012480945650355,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11140939989553032,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3556705703596756,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1489088124623784,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36858379274504006,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11896 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)) .done)
def c12076 : Cut := ⟨12076,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f12076 : AnnotatedLeaf := [⟨⟨410793498138793,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22901661950835993,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23788628891854419,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2250623545520172,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨22705886151578555,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12076 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,1) (.branch (0,3) .done .done) .done) .done)))
def c12458 : Cut := ⟨12458,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,14148475504056880),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,6458161865649291)]⟩
def f12458 : AnnotatedLeaf := [⟨⟨35474068764964789,[2, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10003908470327301,[2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1421660013340923,[9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19937894485185613,[0, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5220062304109308,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩]
def t12458 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (0,0) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done) .done)
def c13052 : Cut := ⟨13052,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f13052 : AnnotatedLeaf := [⟨⟨72021205024959,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26664344165982617,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19035857726216328,[6, 2, 7, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨17455834791323189,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8829536149380840,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t13052 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done))
def cuts : List Cut := [c11398,c11573,c11765,c11894,c11896,c12076,c12458,c13052]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11398,t11398,c11398.box),(f11573,t11573,c11573.box),(f11765,t11765,c11765.box),(f11894,t11894,c11894.box),(f11896,t11896,c11896.box),(f12076,t12076,c12076.box),(f12458,t12458,c12458.box),(f13052,t13052,c13052.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11398 : FifthStrict.CornerKernel.rawCheck f11398 t11398 c11398.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11398 : StrictCut c11398 := physical c11398 f11398 t11398 check11398
theorem check11573 : FifthStrict.CornerKernel.rawCheck f11573 t11573 c11573.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11573 : StrictCut c11573 := physical c11573 f11573 t11573 check11573
theorem check11765 : FifthStrict.CornerKernel.rawCheck f11765 t11765 c11765.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11765 : StrictCut c11765 := physical c11765 f11765 t11765 check11765
theorem check11894 : FifthStrict.CornerKernel.rawCheck f11894 t11894 c11894.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11894 : StrictCut c11894 := physical c11894 f11894 t11894 check11894
theorem check11896 : FifthStrict.CornerKernel.rawCheck f11896 t11896 c11896.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11896 : StrictCut c11896 := physical c11896 f11896 t11896 check11896
theorem check12076 : FifthStrict.CornerKernel.rawCheck f12076 t12076 c12076.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12076 : StrictCut c12076 := physical c12076 f12076 t12076 check12076
theorem check12458 : FifthStrict.CornerKernel.rawCheck f12458 t12458 c12458.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12458 : StrictCut c12458 := physical c12458 f12458 t12458 check12458
theorem check13052 : FifthStrict.CornerKernel.rawCheck f13052 t13052 c13052.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13052 : StrictCut c13052 := physical c13052 f13052 t13052 check13052
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11398
  · exact area11573
  · exact area11765
  · exact area11894
  · exact area11896
  · exact area12076
  · exact area12458
  · exact area13052
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0864
