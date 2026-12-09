import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0102
def c13085 : Cut := ⟨13085,[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,5919981710178516),(-21757574346970227,-16318180760227671),(4772308160145452,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f13085 : AnnotatedLeaf := [⟨⟨21927982414361799,[0, 2, 6, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨21474854431207377,[9, 5, 6, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13309809283579841,[8, 9, 6, 1, 11, 7]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15344947908778917,[2, 10, 1, 11, 7, 8, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t13085 : CornerProof.Search := (.branch (0,0) .done .done)
def c13087 : Cut := ⟨13087,[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5919981710178516,6458161865649291),(-21757574346970227,-16318180760227671),(5132351134515363,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f13087 : AnnotatedLeaf := [⟨⟨21927982414361799,[0, 2, 6, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨21474854431207377,[9, 5, 6, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13309809283579841,[8, 9, 6, 1, 11, 7]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15344947908778917,[2, 10, 1, 11, 7, 8, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t13087 : CornerProof.Search := (.branch (0,0) .done .done)
def c13146 : Cut := ⟨13146,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f13146 : AnnotatedLeaf := [⟨⟨11624637459088383,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26470819491356174,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨32299159722531541,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1662977364951835,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t13146 : CornerProof.Search := (.branch (0,1) .done .done)
def c13161 : Cut := ⟨13161,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f13161 : AnnotatedLeaf := [⟨⟨5655253855070997,[0, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42392464645462147,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17792254963068623,[0, 9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6217620574326166,[4, 12, 0, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t13161 : CornerProof.Search := (.branch (1,0) .done .done)
def c13198 : Cut := ⟨13198,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(289726291803939,4305441243766194)]⟩
def f13198 : AnnotatedLeaf := [⟨⟨6320458572143253,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9852918113236180,[7, 0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7358979565919520,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨48525237786628980,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t13198 : CornerProof.Search := (.branch (2,3) .done .done)
def c13211 : Cut := ⟨13211,[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f13211 : AnnotatedLeaf := [⟨⟨525199340718011,[0, 9, 5, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨40275477929141095,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12046526325546069,[5, 1, 3, 4, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨19210390442522759,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t13211 : CornerProof.Search := (.branch (2,0) .done .done)
def c13217 : Cut := ⟨13217,[(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f13217 : AnnotatedLeaf := [⟨⟨525199340718011,[0, 9, 5, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨40275477929141095,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12046526325546069,[5, 1, 3, 4, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨19210390442522759,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t13217 : CornerProof.Search := (.branch (2,0) .done .done)
def c13350 : Cut := ⟨13350,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13350 : AnnotatedLeaf := [⟨⟨23239977687106024,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8569971428229384,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16541646635549220,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23705998287043306,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13350 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c13085,c13087,c13146,c13161,c13198,c13211,c13217,c13350]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13085,t13085,c13085.box),(f13087,t13087,c13087.box),(f13146,t13146,c13146.box),(f13161,t13161,c13161.box),(f13198,t13198,c13198.box),(f13211,t13211,c13211.box),(f13217,t13217,c13217.box),(f13350,t13350,c13350.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13085 : FifthStrict.CornerKernel.rawCheck f13085 t13085 c13085.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13085 : StrictCut c13085 := physical c13085 f13085 t13085 check13085
theorem check13087 : FifthStrict.CornerKernel.rawCheck f13087 t13087 c13087.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13087 : StrictCut c13087 := physical c13087 f13087 t13087 check13087
theorem check13146 : FifthStrict.CornerKernel.rawCheck f13146 t13146 c13146.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13146 : StrictCut c13146 := physical c13146 f13146 t13146 check13146
theorem check13161 : FifthStrict.CornerKernel.rawCheck f13161 t13161 c13161.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13161 : StrictCut c13161 := physical c13161 f13161 t13161 check13161
theorem check13198 : FifthStrict.CornerKernel.rawCheck f13198 t13198 c13198.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13198 : StrictCut c13198 := physical c13198 f13198 t13198 check13198
theorem check13211 : FifthStrict.CornerKernel.rawCheck f13211 t13211 c13211.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13211 : StrictCut c13211 := physical c13211 f13211 t13211 check13211
theorem check13217 : FifthStrict.CornerKernel.rawCheck f13217 t13217 c13217.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13217 : StrictCut c13217 := physical c13217 f13217 t13217 check13217
theorem check13350 : FifthStrict.CornerKernel.rawCheck f13350 t13350 c13350.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13350 : StrictCut c13350 := physical c13350 f13350 t13350 check13350
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13085
  · exact area13087
  · exact area13146
  · exact area13161
  · exact area13198
  · exact area13211
  · exact area13217
  · exact area13350
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0102
