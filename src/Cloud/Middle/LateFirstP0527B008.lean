import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0527B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR00L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11301783264886259),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(11301783264886259,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨38217317910881280,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨12030858903182848,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨21809417223863808,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨20211081730797824,[4, 0, 9, 7, 1, 11]⟩,.terminal⟩,⟨⟨51846512307130112,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done
def boxR02 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨51390859278968320,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨8915759793596928,[0, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨11750974965362688,[0, 7, 10, 1, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def boxR03L : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def boxR03LL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def boxR03LLL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def boxR03LLLL : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def boxR03LLLLL : Box := [(0,4716158501352293),(313035020527258482,313919300246262037),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def boxR03LLLLLL : Box := [(0,4716158501352293),(313035020527258482,313477160386760259),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def ruleR03LLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 8, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR03LLLLLR : Box := [(0,4716158501352293),(313477160386760259,313919300246262037),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def ruleR03LLLLLR : FullHigh.Rule := .corner [⟨⟨51100723173635328,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2549553534081792,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18407317330210816,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR03LLLLR : Box := [(0,4716158501352293),(313919300246262037,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def ruleR03LLLLR : FullHigh.Rule := .corner [⟨⟨51100723173635328,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2549553534081792,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18407317330210816,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR03LLLR : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def ruleR03LLLR : FullHigh.Rule := .corner [⟨⟨27283326010648064,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨44774268027279872,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done
def boxR03LLR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-9858900875970885,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨51100723173635328,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2549553534081792,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18407317330210816,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR03LR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(11032693187150872,11301783264886259),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨51100723173635328,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2549553534081792,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18407317330210816,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(11301783264886259,11839963420357033),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨51100723173635328,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2549553534081792,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18407317330210816,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR04L : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR04LL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR04LLL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR04LLLL : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR04LLLLL : Box := [(0,4716158501352293),(313035020527258482,313919300246262037),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR04LLLLLL : Box := [(0,4716158501352293),(313035020527258482,313477160386760259),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR04LLLLLLL : Box := [(0,4716158501352293),(313035020527258482,313477160386760259),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR04LLLLLLL : FullHigh.Rule := .corner [⟨⟨51100723173635328,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2549553534081792,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18407317330210816,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR04LLLLLLR : Box := [(0,4716158501352293),(313035020527258482,313477160386760259),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR04LLLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR04LLLLLR : Box := [(0,4716158501352293),(313477160386760259,313919300246262037),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR04LLLLLR : FullHigh.Rule := .corner [⟨⟨51100723173635328,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2549553534081792,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18407317330210816,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR04LLLLR : Box := [(0,4716158501352293),(313919300246262037,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR04LLLLR : FullHigh.Rule := .corner [⟨⟨51100723173635328,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2549553534081792,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18407317330210816,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR04LLLR : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10198862975142295,-9858900875970885),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR04LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done
def boxR04LLR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-9858900875970885,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨51100723173635328,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2549553534081792,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18407317330210816,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR04LR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(11032693187150872,11301783264886259),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨51100723173635328,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2549553534081792,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18407317330210816,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(11301783264886259,11839963420357033),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨51100723173635328,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2549553534081792,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18407317330210816,[0, 7, 1, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(15069044353181679,16222592038280717),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done
def boxR06 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(15069044353181679,16220857611992224),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done
def boxR07 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done
def boxR08 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(15069044353181679,16222592038280717),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done
def boxR09 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10198862975142295,-9518938776799475),(15069044353181679,16099722311231003),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(15069044353181679,16457794510403977),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done
def boxR11 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(15069044353181679,16457794510403977),(-2719696793371279,0),(0,4305441243766194)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done
def boxR12 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(15069044353181679,16457794510403977),(-2719696793371279,0),(0,4305441243766194)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done
def boxR13 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(15069044353181679,16457794510403977),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done
def boxR14 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(15069044353181679,16457794510403977),(-2719696793371279,0),(4305441243766194,8432618485066019)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done
def boxR15 : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,16849541384998695),(-2719696793371279,0),(0,4305441243766194)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 5, 0]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03LLLLLL,boxR03LLLLLL),(ruleR03LLLLLR,boxR03LLLLLR),(ruleR03LLLLR,boxR03LLLLR),(ruleR03LLLR,boxR03LLLR),(ruleR03LLR,boxR03LLR),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04LLLLLLL,boxR04LLLLLLL),(ruleR04LLLLLLR,boxR04LLLLLLR),(ruleR04LLLLLR,boxR04LLLLLR),(ruleR04LLLLR,boxR04LLLLR),(ruleR04LLLR,boxR04LLLR),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((527,2919,4,0),boxR00),((527,2919,8,0),boxR01),((527,2919,11,0),boxR02),((527,2924,3,0),boxR03),((527,2924,4,0),boxR04),((527,2924,9,0),boxR05),((527,2924,11,0),boxR06),((527,2924,12,0),boxR07),((527,2924,15,0),boxR08),((527,2924,18,0),boxR09),((527,2925,2,0),boxR10),((527,2925,4,0),boxR11),((527,2925,8,0),boxR12),((527,2925,10,0),boxR13),((527,2925,12,0),boxR14),((527,2927,5,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 527 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 527 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (527,2919,4,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (527,2919,8,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (527,2919,11,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03LLLLLL : EfficientHigh.check ruleR03LLLLLL boxR03LLLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR03LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLLLL boxR03LLLLLL).symm.trans geometryR03LLLLLL) hit
theorem geometryR03LLLLLR : EfficientHigh.check ruleR03LLLLLR boxR03LLLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR03LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLLLR boxR03LLLLLR).symm.trans geometryR03LLLLLR) hit
theorem areaR03LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLLLL 1 hit with left | right
  · exact areaR03LLLLLL p w left
  · exact areaR03LLLLLR p w right
theorem geometryR03LLLLR : EfficientHigh.check ruleR03LLLLR boxR03LLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLLR boxR03LLLLR).symm.trans geometryR03LLLLR) hit
theorem areaR03LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLLL 1 hit with left | right
  · exact areaR03LLLLL p w left
  · exact areaR03LLLLR p w right
theorem geometryR03LLLR : EfficientHigh.check ruleR03LLLR boxR03LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLR boxR03LLLR).symm.trans geometryR03LLLR) hit
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLL 0 hit with left | right
  · exact areaR03LLLL p w left
  · exact areaR03LLLR p w right
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (527,2924,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LLLLLLL : EfficientHigh.check ruleR04LLLLLLL boxR04LLLLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LLLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLLLLL boxR04LLLLLLL).symm.trans geometryR04LLLLLLL) hit
theorem geometryR04LLLLLLR : EfficientHigh.check ruleR04LLLLLLR boxR04LLLLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LLLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLLLLR boxR04LLLLLLR).symm.trans geometryR04LLLLLLR) hit
theorem areaR04LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLLLL 3 hit with left | right
  · exact areaR04LLLLLLL p w left
  · exact areaR04LLLLLLR p w right
theorem geometryR04LLLLLR : EfficientHigh.check ruleR04LLLLLR boxR04LLLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLLLR boxR04LLLLLR).symm.trans geometryR04LLLLLR) hit
theorem areaR04LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLLL 1 hit with left | right
  · exact areaR04LLLLLL p w left
  · exact areaR04LLLLLR p w right
theorem geometryR04LLLLR : EfficientHigh.check ruleR04LLLLR boxR04LLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLLR boxR04LLLLR).symm.trans geometryR04LLLLR) hit
theorem areaR04LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLL 1 hit with left | right
  · exact areaR04LLLLL p w left
  · exact areaR04LLLLR p w right
theorem geometryR04LLLR : EfficientHigh.check ruleR04LLLR boxR04LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLR boxR04LLLR).symm.trans geometryR04LLLR) hit
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLL 0 hit with left | right
  · exact areaR04LLLL p w left
  · exact areaR04LLLR p w right
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (527,2924,4,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (527,2924,9,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (527,2924,11,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (527,2924,12,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (527,2924,15,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (527,2924,18,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (527,2925,2,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (527,2925,4,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (527,2925,8,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (527,2925,10,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (527,2925,12,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (527,2927,5,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0527B008
